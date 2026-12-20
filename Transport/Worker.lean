import Transport.Census
import Transport.Cone
import Transport.Parametricity
import Transport.Text

/-!
# The worker: re-elaborate one module, command by command, repairing as it goes

The worker imports the module's dependencies from the search path (the driver puts the shadow
olean directory first, so upstream modules are seen AS CHANGED AND REPAIRED, never as their stale
lake build), then elaborates each command in order. A command that errors is retried from the
state just before it with candidate edits (surgical sub-tactic error-span repairs first, then
`append-closer` and whole-container reproofs, guarded by the kernel statement & axiom ratchet);
the first candidate that elaborates cleanly and passes the ratchet is kept, and the rest of the
file is elaborated after it. Whatever still errors stays in the environment exactly as Lean's own
error recovery leaves it (a failed proof becomes `sorryAx`), so every downstream declaration is
still elaborated and counted: a break does not hide what is behind it. At the end the worker cleans
any stale companion links and writes the module's `.olean` (plus `.olean.server`, `.olean.private`,
`.ir`, and `.ir.sig` when `isModule` is active) into the shadow directory.
-/

namespace Transport
open Lean Elab

/-- Graded parametricity relation spec (`--rel R_MOD:R_NAME` or `--rel R_NAME`) for
type-directed proof transfer via `Transport.Parametricity`. -/
structure RelSpec where
  modName : String
  relName : String
  deriving BEq, Inhabited, Repr

structure Cfg where
  repair : Bool := true
  /-- Simp lemmas or abstract source theorems the change supplies (e.g. section law `p_e` or `--rel` source theorem). -/
  lemmas : Array String := #[]
  /-- Representation-isomorphism specs (`--iso OLD,NEW,EMBED,PROJ,LAW`). -/
  isos : Array IsoSpec := #[]
  /-- Graded parametricity relation specs (`--rel R_MOD:R_NAME`). -/
  rels : Array RelSpec := #[]
  /-- Identifier renames the change implies (`old`, `new`), applied only where a command breaks. -/
  renames : Array (String × String) := #[]
  /-- Syntactic rewrites the change implies, `pattern ==> template` with `?v` holes, parsed as terms. -/
  rewrites : Array (String × String) := #[]
  /-- Extra tactics to try (at surgical step sites first, then whole-proof). -/
  tactics : Array String := #[]
  /-- Enforce kernel `ConstantInfo.type` hash & transitive `collectAxioms` ratchet on `repaired` theorems. -/
  strictStatements : Bool := true
  /-- Permit `ConstantInfo.type` hash changes on `repaired` declarations (still rejects new axioms). -/
  allowTypeChange : Bool := false
  opts : Options := {}
  deriving Inhabited

/-- Effective simp lemmas, automatically including every `--iso` section law without duplicates. -/
def Cfg.effectiveLemmas (cfg : Cfg) : Array String := Id.run do
  let mut out := cfg.lemmas
  for iso in cfg.isos do
    if !iso.law.isEmpty && !out.contains iso.law then
      out := out.push iso.law
  return out

/-- Structural commands never get a census row unless they error. -/
def structural : List String :=
  ["namespace", "section", "end", "open", "variable", «set_option», "universe", "moduleDoc",
   "noncomputableSection", "eoi", "exit", "mutual"]
where «set_option» := "set_option"

structure Out where
  stx : Syntax
  ps : Parser.ModuleParserState
  cs : Command.State
  msgs : Array Message

/-- Parse and elaborate the command at `ps.pos` of `ictx` from state `cs` (messages cleared). -/
def elabOne (ictx : Parser.InputContext) (ps : Parser.ModuleParserState) (cs : Command.State) :
    IO Out := do
  let cs := { cs with messages := {} }
  let scope := cs.scopes.head!
  let pmctx : Parser.ParserModuleContext :=
    { env := cs.env, options := scope.opts, currNamespace := scope.currNamespace,
      openDecls := scope.openDecls }
  let (stx, ps', msgs) := Parser.parseCommand ictx pmctx ps cs.messages
  let cs := { cs with messages := msgs }
  let ctx : Command.Context :=
    { cmdPos := ps.pos, fileName := ictx.fileName, fileMap := ictx.fileMap,
      snap? := none, cancelTk? := none }
  match (← EIO.toIO' <| ((Command.elabCommandTopLevel stx).run ctx).run cs) with
  | .error e =>
    throw <| IO.userError s!"transport: internal error elaborating command: {← e.toMessageData.toString}"
  | .ok ((), cs') => return { stx, ps := ps', cs := cs', msgs := cs'.messages.toArray }

def errorsOf (msgs : Array Message) : Array Message := msgs.filter (·.severity == .error)

def diagsOf (msgs : Array Message) : IO (Array Diag) :=
  msgs.mapM fun m => do
    let t ← m.data.toString
    return { line := m.pos.line, col := m.pos.column, text := t.take 4000 |>.copy }

/-- Evaluate `term` in state `cs` with `#eval` and return what it printed (its `Repr`). -/
def evalRepr (cs : Command.State) (term : String) : IO (Option String) := do
  let src := s!"#eval ({term})"
  let ictx := Parser.mkInputContext src "<transport-eval>"
  let o ← elabOne ictx {} cs
  if !(errorsOf o.msgs).isEmpty then return none
  let infos ← (o.msgs.filter (·.severity == .information)).mapM (·.data.toString)
  let v := (String.intercalate "\n" infos.toList).trimAscii.copy
  if v.isEmpty || v.length > 4000 then return none
  return some v

/-- `revealTrailingWhitespace` from `Lean.Elab.GuardMsgs` (the code action's own formatting). -/
def revealTrailingWs (s : String) : String :=
  s.replace "⏎\n" "⏎⏎\n" |>.replace "\t\n" "\t⏎\n" |>.replace " \n" " ⏎\n"

def guardMsgsDoc (res : String) : String :=
  let res := revealTrailingWs res
  if res.isEmpty then ""
  else if res.length ≤ 100 - 7 && !res.contains '\n' then s!"/-- {res} -/\n"
  else s!"/--\n{res}\n-/\n"

/-- A candidate: replace `[b, e)` of the file by `new`. -/
structure Cand where
  strategy : String
  status : Status
  b : String.Pos.Raw
  e : String.Pos.Raw
  new : String
  transfer : Bool := false

def guardMsgsMarker := "does not match generated message:\n\n"

def afterMarker (m : String) : Option String :=
  match m.splitOn guardMsgsMarker with
  | _ :: rest@(_ :: _) => some (guardMsgsMarker.intercalate rest)
  | _ => none

def mentions (s pat : String) : Bool := (s.splitOn pat).length > 1

private def dedupCands (src : String) (cb ce : String.Pos.Raw) (cs : Array Cand) : Array Cand := Id.run do
  let mut seen : Std.HashSet String := {}
  let origCmd := slice src cb ce
  seen := seen.insert origCmd
  let mut out : Array Cand := #[]
  for c in cs do
    if c.b.byteIdx < cb.byteIdx || c.e.byteIdx > ce.byteIdx then continue
    let relB : String.Pos.Raw := ⟨c.b.byteIdx - cb.byteIdx⟩
    let relE : String.Pos.Raw := ⟨c.e.byteIdx - cb.byteIdx⟩
    let spliced := splice origCmd relB relE c.new
    if !seen.contains spliced then
      seen := seen.insert spliced
      out := out.push c
  return out

/-- The candidate edits for a broken command, cheapest and most surgical first:
1. Pin re-typing (`#guard`, `#guard_msgs`, closed literal `theorem t : a = lit`);
2. Rich proof containers (`declValSimple`, `declValEqns` arms, `whereDecls`, `structInstField`, `binderDefault`):
   a. `--iso` targeted subterm coercion/projection at the error span;
   b. Error-span surgical tactic step repair (`<step> <;> first | ...`, then localized step replacements),
      preserving surrounding `intro`/`rcases`/`have`/`induction` proof structure;
   c. `append-closer` and whole-container reproofs as fallback. -/
def candidates (cfg : Cfg) (src : String) (fm : FileMap) (cs : Command.State) (stx : Syntax)
    (errMsgs : Array Message) (errs : Array String) : IO (Array Cand) := do
  let mut out : Array Cand := #[]
  let inner := innerCmd stx
  let some (cb, ce) := rangeOf stx | return out
  let errPos? : Option String.Pos.Raw := errMsgs[0]?.map fun m => fm.ofPosition m.pos
  let errBlob := String.intercalate "\n" errs.toList

  -- 1. `#guard a == lit` / `#guard a = lit`: re-type the literal to what `a` now evaluates to
  if kindTail inner.getKind == "guardCmd" then
    let t := unparen inner[1]
    let k := kindTail t.getKind
    if (k == "term_==_" || k == "term_=_") && !hasIdent t[2] then
      if let (some a, some (bb, be)) := (textOf src t[0], rangeOf t[2]) then
        if let some v ← evalRepr cs a then
          if v != slice src bb be then
            out := out.push { strategy := "retype-guard", status := .retyped, b := bb, e := be, new := v }

  -- 2. `#guard_msgs` docstring drift: the expected output becomes the generated one
  if kindTail inner.getKind == "guardMsgsCmd" then
    if let some res := errs.findSome? afterMarker then
      let doc := guardMsgsDoc res.trimAscii.copy
      if let some (db, de) := rangeOf inner[0] then
        let de := if slice src de (de + '\n') == "\n" then de + '\n' else de
        out := out.push { strategy := "retype-guard-msgs", status := .retyped, b := db, e := de, new := doc }
      else if let some (ib, _) := rangeOf inner then
        out := out.push { strategy := "retype-guard-msgs", status := .retyped, b := ib, e := ib, new := doc }

  -- 3. Closed concrete-data pin `theorem t : a = lit := …`
  if inner.getKind == ``Lean.Parser.Command.declaration then
    let d := inner[1]
    let dk := kindTail d.getKind
    if dk == "theorem" || dk == "example" then
      let sig := if dk == "theorem" then d[2] else d[1]
      let binders := sig[0]
      if binders.getNumArgs == 0 then
        if let some ts := findKind? sig (fun k => kindTail k == "typeSpec") then
          let ty := unparen ts[1]
          if kindTail ty.getKind == "term_=_" && !hasIdent ty[2] then
            if let (some a, some (bb, be)) := (textOf src ty[0], rangeOf ty[2]) then
              if let some v ← evalRepr cs a then
                if v != slice src bb be then
                  out := out.push { strategy := "retype-theorem", status := .retyped, b := bb, e := be, new := v }

  -- 4. Rich declaration proof containers + surgical error-span repair + `--iso` + whole-body fallback
  if inner.getKind == ``Lean.Parser.Command.declaration then
    let d := inner[1]
    let dk := kindTail d.getKind
    if dk == "theorem" || dk == "example" || dk == "instance" || dk == "definition" ||
       dk == "abbrev" || dk == "structure" || dk == "class_" then
      let allBodies := collectProofBodies d
      -- Prioritize proof containers enclosing `errPos` (smallest span first).
      let targetBodies : Array Syntax :=
        match errPos? with
        | some ep =>
          let enc := allBodies.filter fun b =>
            match rangeOf b with | some (bb, be) => spanContains bb be ep | none => false
          let sortedEnc := enc.qsort fun a b =>
            match rangeOf a, rangeOf b with
            | some (ab, ae), some (bb, be) => spanLen ab ae < spanLen bb be
            | _, _ => false
          if !sortedEnc.isEmpty then sortedEnc else allBodies
        | none => allBodies

      let lemmas := cfg.effectiveLemmas
      let ls := if lemmas.isEmpty then "" else " [" ++ ", ".intercalate lemmas.toList ++ "]"

      let relList := ", ".intercalate (cfg.rels.toList.map (·.relName))
      let transfers := if cfg.rels.isEmpty then #[] else cfg.lemmas.map fun lem =>
        (s!"parametric:{relList}<-{lem}", s!"transport_parametric [{relList}] using {lem}")
      for body in targetBodies do
        let some (bb, be) := rangeOf body | continue
        let orig := slice src bb be

        -- (a) Targeted `--iso` subterm coercion / projection right at `errPos` inside `body`
        if !cfg.isos.isEmpty then
          if let some ep := errPos? then
            if spanContains bb be ep then
              if let some sub := findInnermostTermAt? body ep then
                if let some (tb, te) := rangeOf sub then
                  let subTxt := slice src tb te
                  for iso in cfg.isos do
                    let preferProj := mentions errBlob iso.newType && mentions errBlob iso.oldType &&
                      (errBlob.splitOn iso.newType)[0]!.length < (errBlob.splitOn iso.oldType)[0]!.length
                    if preferProj then
                      out := out.push { strategy := s!"iso-proj:{iso.proj}", status := .repaired, b := tb, e := te, new := s!"({iso.proj} ({subTxt}))" }
                      out := out.push { strategy := s!"iso-embed:{iso.embed}", status := .repaired, b := tb, e := te, new := s!"({iso.embed} ({subTxt}))" }
                    else
                      out := out.push { strategy := s!"iso-embed:{iso.embed}", status := .repaired, b := tb, e := te, new := s!"({iso.embed} ({subTxt}))" }
                      out := out.push { strategy := s!"iso-proj:{iso.proj}", status := .repaired, b := tb, e := te, new := s!"({iso.proj} ({subTxt}))" }

        -- (b) Surgical sub-tactic error-span repair (BEFORE whole-body replacement!)
        if let some ep := errPos? then
          if spanContains bb be ep then
            if let some (step, _) := findInnermostTacticStep? body ep then
              -- If `step` is `have h : P := <non-by term>` failing in `<non-by term>`, repair just the RHS term first!
              if let some rhs := findHaveNonByRhs? step ep then
                if let some (rb, re) := rangeOf rhs then
                  let rhsTacs : Array (String × String) :=
                    #[("have-rhs:simp", s!"(by simp{ls})"),
                      ("have-rhs:simp_all", s!"(by simp_all{ls})"),
                      ("have-rhs:omega", "(by omega)"),
                      ("have-rhs:grind", "(by grind)"),
                      ("have-rhs:rfl", "(by rfl)"),
                      ("have-rhs:simp-omega", s!"(by simp{ls} <;> omega)")] ++
                    cfg.tactics.map (fun t => ("have-rhs:user", s!"(by {t})"))
                  for (nm, repl) in rhsTacs do
                    out := out.push { strategy := s!"surgical:{nm}", status := .repaired, b := rb, e := re, new := repl }

              if let some (sb, se) := rangeOf step then
                let stepOrig := slice src sb se
                let chained :=
                  if !stepOrig.contains '\n' then
                    s!"{stepOrig} <;> first | rfl | omega | grind | (simp_all{ls})"
                  else
                    s!"({stepOrig}) <;> first | rfl | omega | grind | (simp_all{ls})"
                out := out.push { strategy := "surgical:step-chain", status := .repaired, b := sb, e := se, new := chained }

                for (strategy, tac) in transfers do
                  out := out.push {
                    strategy := s!"surgical:{strategy}", status := .repaired,
                    b := sb, e := se, new := tac, transfer := true }

                let mut stepTacs : Array (String × String) :=
                  #[("simp", s!"simp{ls}"),
                    ("simp_all", s!"simp_all{ls}"),
                    ("omega", "omega"),
                    ("grind", "grind"),
                    ("rfl", "rfl"),
                    ("simp-omega", s!"(simp{ls} <;> omega)")]
                for iso in cfg.isos do
                  stepTacs := stepTacs ++ #[
                    (s!"iso-rw:{iso.law}", s!"(rw [{iso.law}] <;> first | rfl | omega | grind | (simp_all{ls}))"),
                    (s!"iso-simpa:{iso.law}", s!"simpa [{iso.law}]"),
                    (s!"iso-proj:{iso.proj}", s!"(apply congrArg {iso.proj} <;> simp{ls})"),
                    (s!"iso-embed:{iso.embed}", s!"(apply congrArg {iso.embed} <;> simp{ls})")
                  ]
                for t in cfg.tactics do
                  stepTacs := stepTacs.push ("user", t)
                for (nm, repl) in stepTacs do
                  out := out.push { strategy := s!"surgical:{nm}", status := .repaired, b := sb, e := se, new := repl }

        -- (c) Graded parametricity transfer candidates (`--rel R_MOD:R_NAME`) + fallback whole-container tactics
        let mut tacs : Array (String × String) := #[]
        for (strategy, tac) in transfers do
          out := out.push {
            strategy := s!"reprove:{strategy}", status := .repaired,
            b := bb, e := be, new := "by " ++ tac, transfer := true }
        if kindTail body.getKind == "byTactic" then
          if let some (tb, _) := rangeOf body[1] then
            let col := (fm.toPosition tb).column
            let pad := String.ofList (List.replicate col ' ')
            tacs := tacs.push ("append-closer",
              orig ++ "\n" ++ pad ++ s!"all_goals first | rfl | omega | (simp_all{ls}) | grind")
        tacs := tacs ++ #[
          ("simp", s!"by simp{ls}"),
          ("simp_all", s!"by simp_all{ls}"),
          ("omega", "by omega"),
          ("simp-omega", s!"by simp{ls} <;> omega"),
          ("rfl", "by rfl"),
          ("grind", "by grind")
        ]
        for iso in cfg.isos do
          tacs := tacs ++ #[
            (s!"iso-simpa:{iso.law}", s!"by simpa [{iso.law}]"),
            (s!"iso-proj:{iso.proj}", s!"by apply congrArg {iso.proj}; simp{ls}"),
            (s!"iso-embed:{iso.embed}", s!"by apply congrArg {iso.embed}; simp{ls}")
          ]
        if mentions orig "native_decide" then tacs := tacs.push ("native_decide", "by native_decide")
        else if mentions orig "decide" then tacs := tacs.push ("decide", "by decide")
        for t in cfg.tactics do tacs := tacs.push ("user", s!"by {t}")
        for (nm, t) in tacs do
          out := out.push { strategy := s!"reprove:{nm}", status := .repaired, b := bb, e := be, new := t }

  return dedupCands src cb ce out

/-- The change-implied edits of a broken command (renames, then term rewrites): `(newText, strategy)`. -/
def changeEdits (cfg : Cfg) (src : String) (cs : Command.State) (stx : Syntax) : Option (String × Edit) := Id.run do
  let some (cb, ce) := rangeOf stx | return none
  let cmdText := slice src cb ce
  let mut t := cfg.renames.foldl (fun t (o, n) => replaceWord t o n) cmdText
  let mut strat := if t != cmdText then #["rename"] else #[]
  if !cfg.rewrites.isEmpty then
    let pmctx : Parser.ParserModuleContext :=
      { env := cs.env, options := cs.scopes.head!.opts,
        currNamespace := cs.scopes.head!.currNamespace, openDecls := cs.scopes.head!.openDecls }
    for (p, tmpl) in cfg.rewrites do
      let .ok pat := Parser.runParserCategory cs.env `term p | continue
      let ictx := Parser.mkInputContext t "<transport-rewrite>"
      let (cstx, _, _) := Parser.parseCommand ictx pmctx {} {}
      let sites := rewriteSites t pat tmpl cstx
      if !sites.isEmpty then
        t := applyEdits t sites
        strat := strat.push s!"rewrite[{p}]"
  if t == cmdText then return none
  return some (splice src cb ce t, { strategy := ",".intercalate strat.toList, old := cmdText, new := t })

/-- Read the original module in its own kernel environment. Looking up external
axioms in the shadow instead would silently grandfather newly introduced axioms.
The worker runs synchronously in a dedicated process. Import only on the first
viable edit and never execute initializers from the old module. -/
structure BaseRatchet where
  env? : Option Environment := none
  byUser : Std.HashMap Name Name := {}

private def baselineLoader (mod : Name) : IO (IO BaseRatchet) := do
  let cache ← IO.mkRef (none : Option BaseRatchet)
  return do
    if let some base ← cache.get then return base
    let current ← searchPathRef.get
    let sp := match ← IO.getEnv "TRANSPORT_BASE_LEAN_PATH" with
      | some p => System.SearchPath.parse p
      | none => current
    let mut base : BaseRatchet := {}
    if (← Lean.SearchPath.findModuleWithExt sp "olean" mod).isSome then
      try
        searchPathRef.set sp
        let env ← importModules #[{ module := mod }] {} (loadExts := false)
        let some idx := env.getModuleIdx? mod | throw <| IO.userError s!"missing baseline {mod}"
        let mut byUser := {}
        for n in env.header.moduleData[idx.toNat]!.constNames do
          byUser := Std.HashMap.insert byUser (privateToUserName n) n
        base := { env? := some env, byUser }
      finally
        searchPathRef.set current
    cache.set (some base)
    return base

private def standardLogicAxioms : Array Name :=
  #[``propext, ``Quot.sound, ``Classical.choice]

/-- Check every accepted edit, including direct rewrites. Only an explicitly
reported data pin or `--allow-type-change` may change a theorem's type. -/
private def checkCandidateRatchet (cfg : Cfg) (base : BaseRatchet) (declLabel : String)
    (preEnv postEnv : Environment) (pin := false) :
    Option Finding := Id.run do
  let statement := fun (name : Name) (detail : String) =>
    some (Finding.mk "P0" "ratchet.statement_changed" name.toString detail)
  let original := fun (n : Name) => do
    let env ← base.env?
    let name ← base.byUser[privateToUserName n]?
    env.find? name
  let added := postEnv.constants.map₂.toList.filter fun (n, _) => !preEnv.constants.map₂.contains n
  if let some (.thmInfo b) := original declLabel.toName then
    if !added.any (fun (n, ci) => privateToUserName n == privateToUserName b.name && ciKind ci == "theorem") then
      return statement (privateToUserName b.name) s!"theorem `{declLabel}` missing after candidate edit"
  for (n, ci) in added do
    let u := privateToUserName n
    if isAuxConstant n && u != declLabel.toName then continue
    let before := original n
    let allowed := match base.env?, before with
      | some env, some b => collectAxiomsOf env b.name
      | _, _ => #[]
    let extra := (collectAxiomsOf postEnv n).filter fun ax =>
      ax == ``sorryAx || (!allowed.contains ax && !standardLogicAxioms.contains ax)
    if !extra.isEmpty then
      let axs := ", ".intercalate (extra.toList.map toString)
      return some ⟨"P0", "ratchet.axiom_widened", u.toString, s!"widened axioms of `{u}` with [{axs}]"⟩
    if let some (.thmInfo b) := before then
      if ciKind ci != "theorem" then
        return statement u s!"replaced theorem `{u}` with {ciKind ci}"
      if cfg.strictStatements && !cfg.allowTypeChange && !(pin && u == declLabel.toName) then
        let old := hashExpr b.levelParams b.type
        let new := hashExpr ci.levelParams ci.type
        if old != new then
          return statement u s!"mutated kernel statement type of `{u}` ({old} -> {new})"
  return none

/-- When a `broken` or `residual` command's raw diagnostic messages do not include a `⊢` goal block
(for example `` `simp` made no progress `` or an `unknown identifier` on a middle tactic step),
probe `done` at the failing tactic site to capture Lean's exact `unsolved goals` state for clustering. -/
def probeUnsolvedGoals (src fileName : String) (fm : FileMap)
    (ps : Parser.ModuleParserState) (pre : Command.State)
    (stx : Syntax) (errMsgs : Array Message) (diags : Array Diag) :
    IO (Array String) := do
  if diags.any (fun d => mentions d.text "⊢") then return #[]
  let inner := innerCmd stx
  if inner.getKind != ``Lean.Parser.Command.declaration then return #[]
  let bodies := collectProofBodies inner[1]
  let errPos? := errMsgs[0]?.map fun m => fm.ofPosition m.pos
  for body in bodies do
    let some (bb, be) := rangeOf body | continue
    if let some ep := errPos? then
      if !spanContains bb be ep then continue
      if kindTail body.getKind == "byTactic" then
        if let some (step, _) := findInnermostTacticStep? body ep then
          if let some (sb, _) := rangeOf step then
            let probeTxt := splice src sb be "done"
            let oP ← elabOne (Parser.mkInputContext probeTxt fileName) ps pre
            let pDiags ← diagsOf (errorsOf oP.msgs)
            let gs := (pDiags.map (·.text)).filter (mentions · "⊢")
            if !gs.isEmpty then return gs
    let probeWhole := splice src bb be "by done"
    let oW ← elabOne (Parser.mkInputContext probeWhole fileName) ps pre
    let wDiags ← diagsOf (errorsOf oW.msgs)
    let gs := (wDiags.map (·.text)).filter (mentions · "⊢")
    if !gs.isEmpty then return gs
  return #[]

structure St where
  text : String
  ictx : Parser.InputContext
  ps : Parser.ModuleParserState
  cs : Command.State
  base : IO BaseRatchet
  records : Array Record := #[]
  patched : Bool := false
  /-- Byte offsets of `transport:gen` markers already regenerated. -/
  genDone : Array Nat := #[]
  /-- Where the previous command's syntax ended: the parser has already consumed the comments
  after it (they are trailing whitespace), so generated-region markers are looked for from here. -/
  prevTail : String.Pos.Raw := 0

def tailOf (stx : Syntax) (ps : Parser.ModuleParserState) : String.Pos.Raw :=
  (stx.getTailPos? true).getD ps.pos

def genMarker := "-- transport:gen "
def genEnd := "-- transport:end"

/-- Scan the comments between `pos` and the next command for a `-- transport:gen TERM` line.
Returns (marker offset, TERM, region start, region end): the region is every line after the marker
up to the line holding `-- transport:end`. -/
def findGen (text : String) (pos : String.Pos.Raw) : Option (Nat × String × String.Pos.Raw × String.Pos.Raw) := Id.run do
  let rest := slice text pos text.rawEndPos
  let mut off := pos.byteIdx
  for ln in rest.splitOn "\n" do
    let t := ln.trimAscii.copy
    if t.startsWith genMarker then
      let term := (t.drop genMarker.length).copy.trimAscii.copy
      let rs := off + ln.utf8ByteSize + 1
      let tail := slice text ⟨rs⟩ text.rawEndPos
      match tail.splitOn genEnd with
      | before :: _ :: _ =>
        let lines := before.splitOn "\n"
        let lastLen := (lines.getLast?.getD "").utf8ByteSize
        return some (off, term, ⟨rs⟩, ⟨rs + before.utf8ByteSize - lastLen⟩)
      | _ => return none
    if t.isEmpty || t.startsWith "--" then
      off := off + ln.utf8ByteSize + 1
      continue
    return none
  return none

/-- Evaluate a `String`-valued generator `term` in state `cs` (what it prints, verbatim). -/
def evalString (cs : Command.State) (term : String) : IO (Except String String) := do
  let src := s!"#eval IO.print ({term} : String)"
  let ictx := Parser.mkInputContext src "<transport-gen>"
  let o ← elabOne ictx {} cs
  let errs := errorsOf o.msgs
  if !errs.isEmpty then
    return .error (String.intercalate "\n" ((← errs.mapM (·.data.toString)).toList))
  let infos ← (o.msgs.filter (·.severity == .information)).mapM (·.data.toString)
  return .ok (String.join infos.toList)

partial def loop (cfg : Cfg) (st : St) : IO St := do
  let pre := st.cs
  -- a generated region: its text IS its generator's output in the current environment
  if let some (moff, term, rb, re) := (if cfg.repair then findGen st.text st.prevTail else none) then
    if !st.genDone.contains moff then
      let line := (st.ictx.fileMap.toPosition ⟨moff⟩).line
      match ← evalString pre term with
      | .error e =>
        let r : Record := { name := s!"gen@{line}", kind := "transport-gen", line := line, endLine := line, status := .residual, errors := #[{ line := line, col := 0, text := s!"generator `{term}` failed: {e}" }] }
        return ← loop cfg { st with records := st.records.push r, genDone := st.genDone.push moff }
      | .ok gen =>
        let gen := if gen.endsWith "\n" || gen.isEmpty then gen else gen ++ "\n"
        let old := slice st.text rb re
        if gen == old then
          return ← loop cfg { st with genDone := st.genDone.push moff }
        let text' := splice st.text rb re gen
        let ictx' := Parser.mkInputContext text' st.ictx.fileName
        let e : Edit := { strategy := s!"regenerate[{term}]", old := old, new := gen }
        let r : Record := { name := s!"gen@{line}", kind := "transport-gen", line := line, endLine := line, status := .rewritten, edits := #[e] }
        return ← loop cfg { st with text := text', ictx := ictx', ps := { st.ps with pos := rb }, records := st.records.push r, genDone := st.genDone.push moff, patched := true }
  let o ← elabOne st.ictx st.ps pre
  if Parser.isTerminalCommand o.stx then return { st with cs := o.cs, ps := o.ps }
  let fm := st.ictx.fileMap
  let b := (o.stx.getPos? true).getD st.ps.pos
  let line := (fm.toPosition b).line
  let endLine := (fm.toPosition ((o.stx.getTailPos? true).getD b)).line
  let (name, kind) := cmdLabel (pre.scopes.head!.currNamespace) o.stx line
  let errs := errorsOf o.msgs
  if errs.isEmpty then
    let records := if structural.contains kind then st.records
      else st.records.push { name := name, kind := kind, line := line, endLine := endLine, status := .closed }
    return ← loop cfg { st with ps := o.ps, cs := o.cs, records, prevTail := tailOf o.stx o.ps }
  let diags ← diagsOf errs
  if !cfg.repair then
    let goals ← probeUnsolvedGoals st.text st.ictx.fileName fm st.ps pre o.stx errs diags
    let r : Record := { name := name, kind := kind, line := line, endLine := endLine, status := .broken, errors := diags, goals := goals }
    return ← loop cfg { st with ps := o.ps, cs := o.cs, records := st.records.push r, prevTail := tailOf o.stx o.ps }
  -- Phase 1 edits are speculative until the entire command passes the ratchet.
  let mut text := st.text
  let mut ictx := st.ictx
  let mut cur := o
  let mut edits : Array Edit := #[]
  let mut findings : Array Finding := #[]
  let mut rejections := #[]
  if let some (t', e) := changeEdits cfg st.text pre o.stx then
    let ictx' := Parser.mkInputContext t' st.ictx.fileName
    let o' ← elabOne ictx' st.ps pre
    if (errorsOf o'.msgs).isEmpty then
      match checkCandidateRatchet cfg (← st.base) name pre.env o'.cs.env with
      | some f =>
        findings := findings.push f
        rejections := rejections.push s!"{e.strategy}: {f.detail}"
      | none =>
        let r : Record := { name, kind, line, endLine, status := .rewritten, errors := diags, edits := #[e] }
        return ← loop cfg { st with
          text := t', ictx := ictx', ps := o'.ps, cs := o'.cs,
          records := st.records.push r, patched := true, prevTail := tailOf o'.stx o'.ps }
    else
      text := t'; ictx := ictx'; cur := o'; edits := #[e]
  -- Keep the actual transfer failures from every container. Reprobing just the
  -- first body loses nested failures and may even ask for a different bridge.
  let curErrs := errorsOf cur.msgs
  let curDiags ← diagsOf curErrs
  let cands ← candidates cfg text ictx.fileMap pre cur.stx curErrs (curDiags.map (·.text))
  let mut transferFailures := #[]
  for c in cands do
    let text' := splice text c.b c.e c.new
    let ictx' := Parser.mkInputContext text' st.ictx.fileName
    let o' ← elabOne ictx' st.ps pre
    let failed := errorsOf o'.msgs
    if !failed.isEmpty then
      if c.transfer then
        let missingBridges := failed.flatMap fun m => Parametricity.bridgeSignatures m.data
        let detail := "\n".intercalate (← failed.mapM (·.data.toString)).toList
        transferFailures := transferFailures.push { tactic := c.new, detail, missingBridges : TransferFailure }
      continue
    match checkCandidateRatchet cfg (← st.base) name pre.env o'.cs.env (c.status == .retyped) with
    | some f =>
      unless findings.contains f do findings := findings.push f
      rejections := rejections.push s!"{c.strategy}: {f.detail}"
    | none =>
      let edit : Edit := { strategy := c.strategy, old := slice text c.b c.e, new := c.new }
      let r : Record := {
        name, kind, line, endLine, status := c.status, errors := diags, edits := edits.push edit
        ratchetFindings := findings, ratchetRejections := rejections
      }
      return ← loop cfg { st with
        text := text', ictx := ictx', ps := o'.ps, cs := o'.cs,
        records := st.records.push r, patched := true, prevTail := tailOf o'.stx o'.ps }
  let goals ← probeUnsolvedGoals st.text st.ictx.fileName fm st.ps pre o.stx errs diags
  let r : Record := {
    name, kind, line, endLine, status := .residual, errors := diags, goals, transferFailures
    ratchetFindings := findings, ratchetRejections := rejections
  }
  loop cfg { st with ps := o.ps, cs := o.cs, records := st.records.push r, prevTail := tailOf o.stx o.ps }

/-- Re-elaborate module `mod` from `file`; write its `.olean` (and module companions) to `olean?`,
its repaired source to `patched?` (only if a repair was kept), and return the report. -/
def runModule (cfg : Cfg) (mod : Name) (file : System.FilePath) (olean? patched? : Option System.FilePath) :
    IO ModuleReport := do
  let t0 ← IO.monoMsNow
  let baseRatchet ← baselineLoader mod
  let text ← IO.FS.readFile file
  let ictx := Parser.mkInputContext text file.toString
  let (header, ps, msgs) ← Parser.parseHeader ictx
  let opts := Elab.async.set cfg.opts false
  -- the `#guard_msgs` re-type reads the generated output from the error, so ask for it whole, not as a diff
  let opts := opts.insert `guard_msgs.diff (.ofBool false)
  let hStx : Elab.HeaderSyntax := ⟨header⟩
  let isMod := hStx.isModule
  -- If `--rel R_MOD:R_NAME` specifies an extra relation module not yet imported by `file`,
  -- import it with Transport.Parametricity. Missing dependencies are header errors.
  let mut imports := hStx.imports
  let mut extraImports := ""
  if cfg.repair && !cfg.rels.isEmpty then
    let mut wantMods : Array Name := #[`Transport.Parametricity]
    for r in cfg.rels do
      if !r.modName.isEmpty then
        wantMods := wantMods.push r.modName.toName
    for wm in wantMods do
      if wm != mod && !imports.any (·.module == wm) then
        imports := imports.push { module := wm }
        extraImports := extraImports ++ s!"import {wm}\n"
  let (env, msgs) ← Elab.processHeaderCore hStx.startPos imports isMod
    opts msgs ictx (mainModule := mod) (headerStx? := some hStx)
  let mut rep : ModuleReport := { module := mod.toString, file := file.toString }
  if msgs.hasErrors then
    let ds ← diagsOf (errorsOf msgs.toArray)
    return { rep with headerError := some (String.intercalate "\n" (ds.map (·.text)).toList) }

  let cs := Command.mkState env {} opts
  let cs := { cs with infoState := { enabled := false } }
  let st ← loop cfg { text, ictx, ps, cs, base := baseRatchet, prevTail := (header.raw.getTailPos? true).getD 0 }
  rep := { rep with records := st.records, patched := st.patched }
  if let some p := olean? then
    for cp in companionPaths p do removeIfPresent cp
    if let some d := p.parent then IO.FS.createDirAll d
    writeModule st.cs.env p (writeIR := true)
    rep := { rep with oleanWritten := true }
  if st.patched then
    if let some p := patched? then
      if let some d := p.parent then IO.FS.createDirAll d
      -- Keep the same imports when the patch is built outside the worker.
      let endHeader := (header.raw.getTailPos? true).getD 0
      let patched := if extraImports.isEmpty then st.text else
        let insertion := if endHeader == 0 then extraImports else "\n" ++ extraImports.trimAsciiEnd.copy
        splice st.text endHeader endHeader insertion
      IO.FS.writeFile p patched
  let t1 ← IO.monoMsNow
  return { rep with seconds := (t1 - t0).toFloat / 1000 }

end Transport
