import Transport.Census
import Transport.Text

/-!
# The worker: re-elaborate one module, command by command, repairing as it goes

The worker imports the module's dependencies from the search path (the driver puts the shadow
olean directory first, so upstream modules are seen AS CHANGED AND REPAIRED, never as their stale
lake build), then elaborates each command in order. A command that errors is retried from the
state just before it with candidate edits; the first candidate that elaborates with no error is
kept, and the rest of the file is elaborated after it. Whatever still errors stays in the
environment exactly as Lean's own error recovery leaves it (a failed proof becomes `sorryAx`), so
every downstream declaration is still elaborated and counted: a break does not hide what is
behind it. At the end the worker writes the module's olean into the shadow directory.
-/

namespace Transport
open Lean Elab

structure Cfg where
  repair : Bool := true
  /-- Simp lemmas the change supplies, e.g. the section law `p_e : p (e x) = x`. -/
  lemmas : Array String := #[]
  /-- Identifier renames the change implies (`old`, `new`), applied only where a command breaks. -/
  renames : Array (String × String) := #[]
  /-- Syntactic rewrites the change implies, `pattern ==> template` with `?v` holes, parsed as terms. -/
  rewrites : Array (String × String) := #[]
  /-- Extra whole-proof tactics to try, after the built-in ones. -/
  tactics : Array String := #[]
  opts : Options := {}
  deriving Inhabited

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

def guardMsgsMarker := "does not match generated message:\n\n"

def afterMarker (m : String) : Option String :=
  match m.splitOn guardMsgsMarker with
  | _ :: rest@(_ :: _) => some (guardMsgsMarker.intercalate rest)
  | _ => none

def mentions (s pat : String) : Bool := (s.splitOn pat).length > 1

/-- The candidate edits for a broken command, cheapest and most specific first. -/
def candidates (cfg : Cfg) (src : String) (fm : FileMap) (cs : Command.State) (stx : Syntax)
    (errs : Array String) : IO (Array Cand) := do
  let mut out : Array Cand := #[]
  let inner := innerCmd stx
  let some (cb, ce) := rangeOf stx | return out
  let cmdText := slice src cb ce
  let _ := cmdText
  -- 2. `#guard a == lit` / `#guard a = lit`: re-type the literal to what `a` now evaluates to
  if kindTail inner.getKind == "guardCmd" then
    let t := unparen inner[1]
    let k := kindTail t.getKind
    if (k == "term_==_" || k == "term_=_") && !hasIdent t[2] then
      if let (some a, some (bb, be)) := (textOf src t[0], rangeOf t[2]) then
        if let some v ← evalRepr cs a then
          if v != slice src bb be then
            out := out.push { strategy := "retype-guard", status := .retyped, b := bb, e := be, new := v }
  -- 3. `#guard_msgs` docstring drift: the expected output becomes the generated one
  if kindTail inner.getKind == "guardMsgsCmd" then
    if let some res := errs.findSome? afterMarker then
        let doc := guardMsgsDoc res.trimAscii.copy
        if let some (db, de) := rangeOf inner[0] then
          -- the docstring is followed by its newline in the source; keep everything after it
          let de := if slice src de (de + '\n') == "\n" then de + '\n' else de
          out := out.push { strategy := "retype-guard-msgs", status := .retyped, b := db, e := de, new := doc }
        else if let some (ib, _) := rangeOf inner then
          out := out.push { strategy := "retype-guard-msgs", status := .retyped, b := ib, e := ib, new := doc }
  -- 4. a closed concrete-data pin `theorem t : a = lit := …`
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
  -- 5. proof repair: the statement is kept, the proof term is replaced
  if inner.getKind == ``Lean.Parser.Command.declaration then
    let d := inner[1]
    let dk := kindTail d.getKind
    if dk == "theorem" || dk == "example" || dk == "instance" || dk == "definition" || dk == "abbrev" then
      if let some dv := findKind? d (fun k => kindTail k == "declValSimple") then
        let body := dv[1]
        if let some (bb, be) := rangeOf body then
          let orig := slice src bb be
          let ls := if cfg.lemmas.isEmpty then "" else " [" ++ ", ".intercalate cfg.lemmas.toList ++ "]"
          let mut tacs : Array (String × String) := #[]
          -- (a) keep the original proof, close what it leaves
          if kindTail body.getKind == "byTactic" then
            if let some (tb, _) := rangeOf body[1] then
              let col := (fm.toPosition tb).column
              let pad := String.ofList (List.replicate col ' ')
              tacs := tacs.push ("append-closer",
                orig ++ "\n" ++ pad ++ s!"all_goals first | rfl | omega | (simp_all{ls}) | grind")
          tacs := tacs ++ #[("simp", s!"by simp{ls}"), ("simp_all", s!"by simp_all{ls}"),
            ("omega", "by omega"), ("simp-omega", s!"by simp{ls} <;> omega"), ("rfl", "by rfl"),
            ("grind", "by grind")]
          if mentions orig "native_decide" then tacs := tacs.push ("native_decide", "by native_decide")
          else if mentions orig "decide" then tacs := tacs.push ("decide", "by decide")
          for t in cfg.tactics do tacs := tacs.push ("user", s!"by {t}")
          for (nm, t) in tacs do
            out := out.push { strategy := s!"reprove:{nm}", status := .repaired, b := bb, e := be, new := t }
  return out

/-- The change-implied edits of a broken command (renames, then term rewrites): `(newText, strategy)`. -/
def changeEdits (cfg : Cfg) (src : String) (cs : Command.State) (stx : Syntax) : Option (String × Edit) := Id.run do
  let some (cb, ce) := rangeOf stx | return none
  let cmdText := slice src cb ce
  let mut t := cfg.renames.foldl (fun t (o, n) => replaceWord t o n) cmdText
  let mut strat := if t != cmdText then #["rename"] else #[]
  -- term rewrites act on the (renamed) command's syntax, so reparse it in the pre-state
  if !cfg.rewrites.isEmpty then
    let pmctx : Parser.ParserModuleContext := { env := cs.env, options := cs.scopes.head!.opts, currNamespace := cs.scopes.head!.currNamespace, openDecls := cs.scopes.head!.openDecls }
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

structure St where
  text : String
  ictx : Parser.InputContext
  ps : Parser.ModuleParserState
  cs : Command.State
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
        -- the region ends at the start of the `transport:end` line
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
  if let some (moff, term, rb, re) := findGen st.text st.prevTail then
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
    let r : Record := { name := name, kind := kind, line := line, endLine := endLine, status := .broken, errors := diags }
    return ← loop cfg { st with ps := o.ps, cs := o.cs, records := st.records.push r, prevTail := tailOf o.stx o.ps }
  -- phase 1: the edits the change itself implies (renames, term rewrites); kept even if not enough
  let mut text := st.text
  let mut ictx := st.ictx
  let mut cur := o
  let mut edits : Array Edit := #[]
  if let some (t', e) := changeEdits cfg st.text pre o.stx then
    let ictx' := Parser.mkInputContext t' st.ictx.fileName
    let o' ← elabOne ictx' st.ps pre
    text := t'; ictx := ictx'; cur := o'; edits := #[e]
    if (errorsOf o'.msgs).isEmpty then
      let r : Record := { name := name, kind := kind, line := line, endLine := endLine, status := .rewritten, errors := diags, edits := edits }
      let st' : St := { st with text := text, ictx := ictx, ps := o'.ps, cs := o'.cs, records := st.records.push r, patched := true, prevTail := tailOf o'.stx o'.ps }
      return ← loop cfg st'
  -- phase 2: re-type pins, re-prove
  let curDiags ← diagsOf (errorsOf cur.msgs)
  let cands ← candidates cfg text ictx.fileMap pre cur.stx (curDiags.map (·.text))
  for c in cands do
    let text' := splice text c.b c.e c.new
    let ictx' := Parser.mkInputContext text' st.ictx.fileName
    let o' ← elabOne ictx' st.ps pre
    if (errorsOf o'.msgs).isEmpty then
      let edit : Edit := { strategy := c.strategy, old := slice text c.b c.e, new := c.new }
      let r : Record := { name := name, kind := kind, line := line, endLine := endLine, status := c.status, errors := diags, edits := edits.push edit }
      let st' : St := { st with text := text', ictx := ictx', ps := o'.ps, cs := o'.cs, records := st.records.push r, patched := true, prevTail := tailOf o'.stx o'.ps }
      return ← loop cfg st'
  let r : Record := { name := name, kind := kind, line := line, endLine := endLine, status := .residual, errors := curDiags, edits := edits }
  loop cfg { st with text := text, ictx := ictx, ps := cur.ps, cs := cur.cs, records := st.records.push r, patched := st.patched || !edits.isEmpty, prevTail := tailOf cur.stx cur.ps }

/-- Re-elaborate module `mod` from `file`; write its olean to `olean?`, its repaired source to
`patched?` (only if a repair was kept), and return the report. -/
def runModule (cfg : Cfg) (mod : Name) (file : System.FilePath) (olean? patched? : Option System.FilePath) :
    IO ModuleReport := do
  let t0 ← IO.monoMsNow
  let text ← IO.FS.readFile file
  let ictx := Parser.mkInputContext text file.toString
  let (header, ps, msgs) ← Parser.parseHeader ictx
  let opts := Elab.async.set cfg.opts false
  -- the `#guard_msgs` re-type reads the generated output from the error, so ask for it whole, not as a diff
  let opts := opts.insert `guard_msgs.diff (.ofBool false)
  let (env, msgs) ← processHeader header opts msgs ictx (mainModule := mod)
  let mut rep : ModuleReport := { module := mod.toString, file := file.toString }
  if msgs.hasErrors then
    let ds ← diagsOf (errorsOf msgs.toArray)
    return { rep with headerError := some (String.intercalate "\n" (ds.map (·.text)).toList) }
  let cs := Command.mkState env {} opts
  let cs := { cs with infoState := { enabled := false } }
  let st ← loop cfg { text, ictx, ps, cs, prevTail := (header.raw.getTailPos? true).getD 0 }
  rep := { rep with records := st.records, patched := st.patched }
  if let some p := olean? then
    if let some d := p.parent then IO.FS.createDirAll d
    writeModule st.cs.env p
    rep := { rep with oleanWritten := true }
  if st.patched then
    if let some p := patched? then
      if let some d := p.parent then IO.FS.createDirAll d
      IO.FS.writeFile p st.text
  let t1 ← IO.monoMsNow
  return { rep with seconds := (t1 - t0).toFloat / 1000 }

end Transport
