import Transport.Census

/-!
# Maestro-style residual goal clustering

Extracts unsolved `⊢ <goal>` blocks from Lean's diagnostic messages across all `residual` and
`broken` commands, canonicalizes metavariables (`?m.123` → `?_`), whitespace/linebreaks, and
local/binder variable names (alpha-normalizing goal-local variables in order of first occurrence
while preserving global constants and `.field` projections), groups identical/alpha-similar
unsolved goal shapes across the repository, and emits a ranked Missing-Bridge-Lemma Cluster Table
for `census.json` and `census.md`.
-/

namespace Transport
open Lean

structure WaitingDecl where
  module : String
  name : String
  line : Nat
  status : String
  rawGoal : String
  detail : String
  repair_proposal : Option String := none
  transferFailures : Array TransferFailure
  remaining_goals : Array String
  failure_scope : String := "uncertain"
  deriving ToJson, FromJson, Inhabited

structure GoalCluster where
  rank : Nat
  kind : String
  signature : String
  exampleGoal : String
  count : Nat
  waiting : Array String
  details : Array WaitingDecl
  deriving ToJson, FromJson, Inhabited

private def isGoalIdentStart (c : Char) : Bool :=
  Lean.isIdFirst c || c == '_' || c == '✝'

private def isGoalIdentChar (c : Char) : Bool :=
  Lean.isIdRest c || c == '✝' ||
  (c.toNat ≥ '₀'.toNat && c.toNat ≤ '₉'.toNat) ||
  (c.toNat ≥ '⁰'.toNat && c.toNat ≤ '⁹'.toNat)

private def isMvarCont (c : Char) : Bool :=
  isGoalIdentChar c || c == '.'

private def reservedWords : List String :=
  ["fun", "forall", "exists", "let", "have", "in", "if", "then", "else", "match", "with",
   "do", "return", "by", "show", "from", "where", "nomatch", "nofun",
   "Prop", "Type", "Sort", "True", "False", "Bool", "Nat", "Int", "String", "Unit",
   "List", "Array", "Option", "some", "none", "true", "false"]

private def isValidIdentToken (s : String) : Bool :=
  if s.isEmpty then false
  else
    let cs := s.toList
    match cs with
    | [] => false
    | h :: t => isGoalIdentStart h && t.all isGoalIdentChar && !reservedWords.contains s

/-- Parse `<id1> [<id2> ...] : <type>` local-context lines printed immediately above `⊢` in Lean's
goal state pretty-printer, returning the declared local binder names. -/
private def parseCtxLineVars (line : String) : Option (Array String) := Id.run do
  if line.isEmpty || line.startsWith " " || line.startsWith "\t" then return none
  if line.startsWith "case " || line.startsWith "error" || line.startsWith "Tactic" ||
     line.startsWith "Hint:" || line.startsWith "Note:" || line.startsWith "unsolved" then
    return none
  -- Must contain ` : ` (not `:=` before `:`)
  let parts := line.splitOn " : "
  match parts with
  | lhs :: _ :: _ =>
    if (lhs.splitOn ":=").length > 1 then return none
    let toks := (lhs.trimAscii.copy.splitOn " ").filter (· != "")
    if toks.isEmpty then return none
    if toks.all isValidIdentToken then
      return some toks.toArray
    return none
  | _ => return none

/-- Extract `(ctxVars, rawGoal)` pairs for every `⊢ <goal>` block in a diagnostic message `txt`. -/
def extractGoalsFromText (txt : String) : Array (Array String × String) := Id.run do
  let lines := txt.splitOn "\n"
  let mut out : Array (Array String × String) := #[]
  let mut ctxVars : Array String := #[]
  let mut curGoalLines : Array String := #[]
  let mut inGoal := false

  for rawLn in lines do
    let trimmed := rawLn.trimAscii.copy
    if inGoal then
      -- Continuation lines of a multi-line `⊢` target are indented and do not start a new `⊢` or `case`.
      let isIndented := rawLn.startsWith " " || rawLn.startsWith "\t"
      let startsTurnstile := trimmed.startsWith "⊢"
      let startsNote := trimmed.startsWith "Hint:" || trimmed.startsWith "Note:" || trimmed.startsWith "case "
      if !trimmed.isEmpty && isIndented && !startsTurnstile && !startsNote then
        curGoalLines := curGoalLines.push trimmed
        continue
      else
        let goalStr := " ".intercalate curGoalLines.toList
        if !goalStr.isEmpty then
          out := out.push (ctxVars, goalStr)
        curGoalLines := #[]
        ctxVars := #[]
        inGoal := false
        -- Fall through to process `rawLn`!

    if trimmed.isEmpty || trimmed.startsWith "case " || trimmed == "unsolved goals" then
      if trimmed.startsWith "case " || trimmed == "unsolved goals" then
        ctxVars := #[]
      continue

    if trimmed.startsWith "⊢" then
      let after := (trimmed.drop 1).copy.trimAscii.copy
      curGoalLines := if after.isEmpty then #[] else #[after]
      inGoal := true
      continue

    if let some vs := parseCtxLineVars rawLn then
      ctxVars := ctxVars ++ vs

  if inGoal then
    let goalStr := " ".intercalate curGoalLines.toList
    if !goalStr.isEmpty then
      out := out.push (ctxVars, goalStr)
  return out

/-- Collapse all runs of ASCII whitespace into single spaces and trim ends. -/
def collapseWs (s : String) : String := Id.run do
  let mut out : Array Char := #[]
  let mut prevSpace := true
  for c in s.toList do
    if c == ' ' || c == '\n' || c == '\t' || c == '\r' then
      if !prevSpace then
        out := out.push ' '
        prevSpace := true
    else
      out := out.push c
      prevSpace := false
  if out.back? == some ' ' then out := out.pop
  return String.ofList out.toList

private inductive GTok where
  | ident (s : String)
  | mvar
  | dot
  | punct (c : Char)
  deriving Inhabited

private def tokenizeGoal (s : String) : Array GTok := Id.run do
  let arr := s.toList.toArray
  let n := arr.size
  let mut i := 0
  let mut toks : Array GTok := #[]
  while i < n do
    let c := arr[i]!
    if c == '?' && i + 1 < n && (isMvarCont arr[i + 1]! || arr[i + 1]! == '_') then
      i := i + 1
      while i < n && isMvarCont arr[i]! do
        i := i + 1
      toks := toks.push .mvar
    else if isGoalIdentStart c then
      let mut buf : Array Char := #[c]
      i := i + 1
      while i < n && isGoalIdentChar arr[i]! do
        buf := buf.push arr[i]!
        i := i + 1
      toks := toks.push (.ident (String.ofList buf.toList))
    else if c == '.' then
      toks := toks.push .dot
      i := i + 1
    else
      toks := toks.push (.punct c)
      i := i + 1
  return toks

/-- Scan tokenized goal for inline binder names introduced after `∀`, `∃`, `fun`, `λ`
up to `,` or `=>` (excluding type annotations after `:`). -/
private def collectInlineBinders (toks : Array GTok) : Array String := Id.run do
  let mut binders : Array String := #[]
  let mut i := 0
  let n := toks.size
  while i < n do
    let isQuant :=
      match toks[i]! with
      | .punct '∀' | .punct '∃' | .punct 'λ' => true
      | .ident "fun" | .ident "forall" | .ident "exists" => true
      | _ => false
    if !isQuant then
      i := i + 1
      continue
    i := i + 1
    let mut inType := false
    let mut depth := 0
    while i < n do
      match toks[i]! with
      | .punct '(' | .punct '{' | .punct '[' =>
        depth := depth + 1
        i := i + 1
      | .punct ')' | .punct '}' | .punct ']' =>
        if depth > 0 then depth := depth - 1
        if depth == 0 then inType := false
        i := i + 1
      | .punct ':' =>
        inType := true
        i := i + 1
      | .punct ',' =>
        if depth == 0 then break
        i := i + 1
      | .punct '=' =>
        if depth == 0 && i + 1 < n then
          if let .punct '>' := toks[i + 1]! then break
        i := i + 1
      | .ident s =>
        if !inType && isValidIdentToken s then
          binders := binders.push s
        i := i + 1
      | _ =>
        i := i + 1
  return binders

/-- Canonicalize an unsolved goal string given its local context variable names `ctxVars`:
1. Normalizes whitespace and linebreaks;
2. Replaces all metavariables (`?m.123`, `?_uniq.4`, `?a`) with `?_`;
3. Alpha-normalizes local context variables, inline quantified binders (`∀`/`∃`/`fun`),
   and Lean inaccessible names (`x✝`) to `v1`, `v2`, ... in order of first appearance,
   preserving `.field` projections and global constant names. -/
def canonicalizeGoal (ctxVars : Array String) (rawGoal : String) : String := Id.run do
  let norm := collapseWs rawGoal
  let toks := tokenizeGoal norm
  let inlineBs := collectInlineBinders toks
  let mut localSet : Std.HashSet String := {}
  for v in ctxVars do
    if !reservedWords.contains v then localSet := localSet.insert v
  for v in inlineBs do
    if !reservedWords.contains v then localSet := localSet.insert v

  let mut ren : Std.HashMap String String := {}
  let mut nextIdx := 1
  let mut out : String := ""
  let mut prevDot := false

  for h : i in [:toks.size] do
    -- Recognize `.` only as a field/namespace dot when immediately adjacent (no space before).
    match toks[i] with
    | .mvar =>
      out := out ++ "?_"
      prevDot := false
    | .dot =>
      out := out ++ "."
      prevDot := true
    | .punct c =>
      out := out.push c
      prevDot := false
    | .ident s =>
      let hasDagger := (s.splitOn "✝").length > 1
      let isNextDot :=
        if h2 : i + 1 < toks.size then
          match toks[i + 1] with | .dot => true | _ => false
        else false
      -- Don't rename namespace prefixes like `Nat.` unless `s` is actually in `localSet`
      -- (e.g., `x.val` where `x` IS a local struct variable in `localSet` SHOULD become `v1.val`!).
      let shouldRename := !prevDot && !reservedWords.contains s &&
        (localSet.contains s || (hasDagger && !isNextDot))
      if shouldRename then
        match ren[s]? with
        | some v => out := out ++ v
        | none =>
          let v := s!"v{nextIdx}"
          nextIdx := nextIdx + 1
          ren := ren.insert s v
          out := out ++ v
      else
        out := out ++ s
      prevDot := false

  return s!"⊢ {collapseWs out}"

/-- Cluster all unsolved `⊢ <goal>` blocks across `residual` and `broken` commands in `reports`. -/
def clusterResidualGoals (reports : Array ModuleReport) : Array GoalCluster := Id.run do
  let mut bySig : Std.HashMap String (String × Array String × Array WaitingDecl) := {}
  for rep in reports do
    for rec in rep.records do
      if rec.status != .residual && rec.status != .broken then continue
      let sources := (rec.errors.map (·.text)) ++ rec.goals
      let goals := sources.flatMap extractGoalsFromText
      let remaining := goals.map fun (_, goal) => collapseWs goal
      let mut items := goals.map fun (vars, goal) =>
        (canonicalizeGoal vars goal, collapseWs goal)
      -- A qualified bridge is already a closed signature. In particular, do
      -- not treat its global identifiers as variables from the failed goal.
      for failure in rec.transferFailures do
        for sig in failure.missingBridges do
          items := items.push (sig, sig)
      let mut seenForDecl : Std.HashSet String := {}
      let label := s!"{rep.module}:{rec.name}@{rec.line}"
      for (sig, rawGoal) in items do
        if seenForDecl.contains sig then continue
        seenForDecl := seenForDecl.insert sig
        let detail : WaitingDecl := {
          module := rep.module, name := rec.name, line := rec.line, status := rec.status.label
          rawGoal, transferFailures := rec.transferFailures, remaining_goals := remaining
          detail := "\n".intercalate (rec.errors.map (·.text)).toList
          repair_proposal := if sig.startsWith "@[parametric]" then some sig else none
          failure_scope := if sig.startsWith "@[parametric]" then "local" else "uncertain"
        }
        let exampleGoal := if sig.startsWith "⊢" then s!"⊢ {rawGoal}" else rawGoal
        let (ex, labels, details) := bySig.getD sig (exampleGoal, #[], #[])
        if !labels.contains label then
          bySig := bySig.insert sig (ex, labels.push label, details.push detail)

  let mut rawClusters : Array GoalCluster := #[]
  for (sig, (ex, blks, dets)) in bySig.toList do
    rawClusters := rawClusters.push {
      rank := 0
      kind := if sig.startsWith "@[parametric]" then "parametric" else "goal"
      signature := sig
      exampleGoal := ex
      count := blks.size
      waiting := blks
      details := dets
    }

  let sorted := rawClusters.qsort fun a b =>
    if a.count != b.count then a.count > b.count
    else if a.kind != b.kind then a.kind == "parametric"
    else a.signature < b.signature

  let mut ranked : Array GoalCluster := #[]
  for h : i in [:sorted.size] do
    ranked := ranked.push { sorted[i] with rank := i + 1 }
  return ranked

/-- Render the Ranked Missing-Bridge-Lemma Cluster Table for `census.md`. -/
def clustersToMarkdown (clusters : Array GoalCluster) : String := Id.run do
  if clusters.isEmpty then return ""
  let mut md := "## Missing-Bridge-Lemma Clusters\n\n"
  md := md ++ "| Rank | Waiting | Canonical Goal Signature | Waiting Declarations |\n"
  md := md ++ "|---:|---:|---|---|\n"
  for c in clusters do
    let sigEsc := (c.signature.replace "\n" " ").replace "|" "\\|"
    let waiting := ", ".intercalate (c.waiting.toList.map fun b => s!"`{b}`")
    md := md ++ s!"| {c.rank} | {c.count} | `{sigEsc}` | {waiting} |\n"
  md := md ++ "\n"
  return md

end Transport
