import Lean

/-! Source text and syntax helpers: ranges, splices, and the few syntax shapes repairs read. -/

namespace Transport
open Lean

def slice (s : String) (b e : String.Pos.Raw) : String := String.Pos.Raw.extract s b e

/-- Replace `[b, e)` of `s` by `r`. -/
def splice (s : String) (b e : String.Pos.Raw) (r : String) : String :=
  slice s 0 b ++ r ++ slice s e s.rawEndPos

def rangeOf (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) := do
  let b ← stx.getPos? (canonicalOnly := true)
  let e ← stx.getTailPos? (canonicalOnly := true)
  return (b, e)

def textOf (src : String) (stx : Syntax) : Option String :=
  (rangeOf stx).map fun (b, e) => slice src b e

/-- The last component of a syntax kind, e.g. `guardCmd` for `Lean.guardCmd`. -/
def kindTail (k : SyntaxNodeKind) : String :=
  match k with
  | .str _ s => s
  | _ => toString k

partial def findKind? (stx : Syntax) (p : SyntaxNodeKind → Bool) : Option Syntax :=
  if p stx.getKind then some stx
  else stx.getArgs.findSome? (findKind? · p)

/-- Constructors a concrete literal may mention. -/
def literalIdents : List Name :=
  [`some, `none, `true, `false, `Option.some, `Option.none, `Bool.true, `Bool.false, `List.nil, `List.cons]

/-- Does `stx` mention an identifier other than a data constructor (so it is not a closed literal)? -/
partial def hasIdent (stx : Syntax) : Bool :=
  match stx with
  | .ident _ _ n _ => !literalIdents.contains n.eraseMacroScopes
  | .node _ _ args => args.any hasIdent
  | _ => false

/-- Strip `(t)` and `set_option .. in` wrappers. -/
partial def unparen (stx : Syntax) : Syntax :=
  if kindTail stx.getKind == "paren" && stx.getNumArgs == 3 then unparen stx[1] else stx

/-- Commands wrapped in `set_option … in` / `open … in`: the innermost command. -/
partial def innerCmd (stx : Syntax) : Syntax :=
  if stx.getKind == ``Lean.Parser.Command.in then innerCmd stx[2] else stx

/-- A human label for a command: its declared name if it has a `declId`, else its kind. -/
def cmdLabel (ns : Name) (stx : Syntax) (line : Nat) : String × String :=
  let inner := innerCmd stx
  let kind :=
    if inner.getKind == ``Lean.Parser.Command.declaration then kindTail inner[1].getKind
    else kindTail inner.getKind
  match findKind? inner (· == ``Lean.Parser.Command.declId) with
  | some d =>
    let n := d[0].getId
    let rootPfx := Name.mkSimple "_root_"
    let full :=
      if rootPfx.isPrefixOf n then n.replacePrefix rootPfx .anonymous
      else if ns.isAnonymous then n else ns ++ n
    (full.toString, kind)
  | none => (s!"{kind}@{line}", kind)

/-- Is `c` a character of one identifier COMPONENT (for whole-component renames: `.` is a boundary,
so `rotated187` is renamed inside `Ns.rotated187.pads` but not inside `rotated187_legal`)? -/
def identChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?'

/-- Whole-word replacement of `old` by `new` (word = maximal run of identifier characters). -/
def replaceWord (s old new : String) : String := Id.run do
  if old.isEmpty then return s
  let cs := s.toList
  let o := old.toList
  let mut out : Array Char := #[]
  let mut i := 0
  let n := cs.length
  let arr := cs.toArray
  while i < n do
    let prevOk := i == 0 || !identChar arr[i-1]!
    let rest := (arr.extract i (i + o.length)).toList
    if prevOk && rest == o && (i + o.length == n || !identChar arr[i + o.length]!) then
      out := out ++ new.toList.toArray
      i := i + o.length
    else
      out := out.push arr[i]!
      i := i + 1
  return String.ofList out.toList

end Transport

namespace Transport
open Lean

/-- Is `stx` a synthetic hole `?v`? Return `v`. -/
def holeName? (stx : Syntax) : Option String :=
  if kindTail stx.getKind == "syntheticHole" then
    match stx[1] with
    | .ident _ _ n _ => some n.toString
    | _ => none
  else none

/-- Match `pat` (with `?v` holes) against `t`, structurally, ignoring source positions. -/
partial def matchStx (pat t : Syntax) (b : Array (String × Syntax)) : Option (Array (String × Syntax)) :=
  match holeName? pat with
  | some v => some (b.push (v, t))
  | none =>
    match pat, t with
    | .atom _ a, .atom _ c => if a == c then some b else none
    | .ident _ _ n _, .ident _ _ m _ => if n.eraseMacroScopes == m.eraseMacroScopes then some b else none
    | .node _ k as, .node _ k' cs =>
      if k != k' || as.size != cs.size then none
      else (as.zip cs).foldlM (fun b (p, c) => matchStx p c b) b
    | .missing, .missing => some b
    | _, _ => none

/-- Instantiate a template: replace each `?v` token by the source text bound to `v`. -/
def instantiate (src : String) (tmpl : String) (b : Array (String × Syntax)) : String :=
  b.foldl (fun t (v, s) => match textOf src s with
    | some txt =>
      let atomic := !(txt.any fun c => c == ' ' || c == '\n')
      t.replace s!"?{v}" (if atomic then txt else s!"({txt})")
    | none => t) tmpl

/-- All outermost, non-overlapping matches of `pat` in `stx`: (range, replacement). -/
partial def rewriteSites (src : String) (pat : Syntax) (tmpl : String) (stx : Syntax) :
    Array (String.Pos.Raw × String.Pos.Raw × String) :=
  match matchStx pat stx #[], rangeOf stx with
  | some b, some (s, e) => #[(s, e, instantiate src tmpl b)]
  | _, _ => stx.getArgs.foldl (fun acc a => acc ++ rewriteSites src pat tmpl a) #[]

/-- Apply edits (sorted, non-overlapping) to `src`. -/
def applyEdits (src : String) (es : Array (String.Pos.Raw × String.Pos.Raw × String)) : String :=
  let es := es.qsort (fun a b => a.1.byteIdx > b.1.byteIdx)
  es.foldl (fun s (b, e, r) => splice s b e r) src

/-- Does `[b, e)` contain `pos`? -/
def spanContains (b e pos : String.Pos.Raw) : Bool :=
  b.byteIdx ≤ pos.byteIdx && pos.byteIdx ≤ e.byteIdx

def spanLen (b e : String.Pos.Raw) : Nat :=
  e.byteIdx - b.byteIdx

/-- Collect all proof/value RHS container bodies inside a declaration syntax tree `d`:
* `declValSimple` (`:= body`)
* `declValEqns` (`| pat => body`)
* `whereDecls` (`where aux ... := body` / equational `where` items)
* `structInstField` (`where field := body` or `{ field := body }`)
* `binderDefault` (`structure` / `class` default field `:= body`) -/
partial def collectProofBodies (stx : Syntax) : Array Syntax := Id.run do
  let mut out : Array Syntax := #[]
  let kt := kindTail stx.getKind
  if kt == "whereDecls" then
    for a in stx.getArgs do
      out := out ++ collectWhereBodies a
    return out
  if kt == "structInstField" then
    for a in stx.getArgs do
      out := out ++ collectFieldBodies a
    return out
  if kt == "declValEqns" then
    if stx.getNumArgs > 0 then
      out := out ++ collectMatchAltRhs stx[0]
    return out
  if kt == "binderDefault" && stx.getNumArgs ≥ 2 then
    out := out.push stx[1]
    return out
  if kt == "declValSimple" && stx.getNumArgs ≥ 2 then
    -- Collect nested `whereDecls` and `structInstField` containers too so smaller spans win first.
    for i in [2:stx.getNumArgs] do
      out := out ++ collectProofBodies stx[i]!
    if kindTail stx[1].getKind == "structInst" then
      out := out ++ collectProofBodies stx[1]
    out := out.push stx[1]
    return out
  for a in stx.getArgs do
    out := out ++ collectProofBodies a
  return out
where
  collectMatchAltRhs (s : Syntax) : Array Syntax := Id.run do
    let mut res : Array Syntax := #[]
    if kindTail s.getKind == "matchAlt" && s.getNumArgs ≥ 4 then
      res := res.push s[3]
      -- Also check any `whereDecls` attached to the match arm, without recursing into inner `match` terms.
      return res
    for a in s.getArgs do
      if kindTail a.getKind == "whereDecls" then
        res := res ++ collectProofBodies a
      else
        res := res ++ collectMatchAltRhs a
    return res
  collectWhereBodies (s : Syntax) : Array Syntax := Id.run do
    let mut res : Array Syntax := #[]
    let k := kindTail s.getKind
    if k == "letIdDecl" && s.getNumArgs ≥ 5 then
      res := res.push s[4]
    else if k == "letEqnsDecl" then
      res := res ++ collectMatchAltRhs s
    else if k == "letPatDecl" && s.getNumArgs ≥ 4 then
      res := res.push s[s.getNumArgs - 1]!
    else
      for a in s.getArgs do
        res := res ++ collectWhereBodies a
    return res
  collectFieldBodies (s : Syntax) : Array Syntax := Id.run do
    let mut res : Array Syntax := #[]
    let k := kindTail s.getKind
    if k == "structInstFieldDef" && s.getNumArgs ≥ 3 then
      res := res.push s[2]
    else if k == "structInstFieldEqns" then
      res := res ++ collectMatchAltRhs s
    else
      for a in s.getArgs do
        res := res ++ collectFieldBodies a
    return res

/-- Unwrap focusing tactic wrappers (`· seq` or `case tag => seq`) to their body `tacticSeq` so
surgical replacement never deletes the bullet or `case` header. -/
private def unwrapFocusTactic (step : Syntax) : Syntax :=
  if step.getKind == ``Lean.cdot && step.getNumArgs ≥ 2 then step[1]
  else if kindTail step.getKind == "case" && step.getNumArgs ≥ 4 then step[3]
  else if kindTail step.getKind == "case'" && step.getNumArgs ≥ 4 then step[3]
  else step

/-- Collect all tactic steps inside any `tacticSeq` (`tacticSeq1Indented` / `tacticSeqBracketed`)
within `stx`, paired with the number of steps in their enclosing `tacticSeq`. -/
partial def collectTacticSteps (stx : Syntax) : Array (Syntax × Nat) := Id.run do
  let mut out : Array (Syntax × Nat) := #[]
  let k := stx.getKind
  if k == ``Lean.Parser.Tactic.tacticSeq1Indented && stx.getNumArgs ≥ 1 then
    let items := stx[0].getArgs
    let nSteps := (items.size + 1) / 2
    let mut i := 0
    while i < items.size do
      let step := items[i]!
      out := out.push (unwrapFocusTactic step, nSteps)
      out := out ++ collectTacticSteps step
      i := i + 2
    return out
  if k == ``Lean.Parser.Tactic.tacticSeqBracketed && stx.getNumArgs ≥ 2 then
    let items := stx[1].getArgs
    let nSteps := (items.size + 1) / 2
    let mut i := 0
    while i < items.size do
      let step := items[i]!
      out := out.push (unwrapFocusTactic step, nSteps)
      out := out ++ collectTacticSteps step
      i := i + 2
    return out
  for a in stx.getArgs do
    out := out ++ collectTacticSteps a
  return out

/-- Find the innermost tactic step inside `body` spanning `errPos`, along with its enclosing
`tacticSeq` step count. -/
def findInnermostTacticStep? (body : Syntax) (errPos : String.Pos.Raw) : Option (Syntax × Nat) := Id.run do
  let steps := collectTacticSteps body
  let mut best : Option (Syntax × Nat × Nat) := none
  for (s, cnt) in steps do
    if let some (sb, se) := rangeOf s then
      if spanContains sb se errPos then
        let len := spanLen sb se
        match best with
        | none => best := some (s, cnt, len)
        | some (_, _, bLen) =>
          if len ≤ bLen then best := some (s, cnt, len)
  return best.map fun (s, cnt, _) => (s, cnt)

/-- If `step` is `have h : P := rhs` where `rhs` is NOT a `byTactic` and `rhs` spans `errPos`,
return `rhs` so surgical repair can replace `rhs` with `(by ...)` while keeping `h` bound! -/
def findHaveNonByRhs? (step : Syntax) (errPos : String.Pos.Raw) : Option Syntax := do
  if kindTail step.getKind != "tacticHave__" then failure
  let ld ← findKind? step (fun k => kindTail k == "letIdDecl")
  if ld.getNumArgs < 5 then failure
  let rhs := ld[4]
  if kindTail rhs.getKind == "byTactic" then failure
  let (rb, re) ← rangeOf rhs
  if spanContains rb re errPos then return rhs else failure

/-- Find the innermost term/ident syntax node inside `root` spanning `errPos` (excluding bare
punctuation/keyword atoms) for targeted `--iso` coercion/projection wrapping. -/
partial def findInnermostTermAt? (root : Syntax) (errPos : String.Pos.Raw) : Option Syntax := Id.run do
  let mut best : Option (Syntax × Nat) := none
  let rec visit (s : Syntax) (acc : Option (Syntax × Nat)) : Option (Syntax × Nat) :=
    let acc' :=
      match s with
      | .atom _ _ | .missing => acc
      | .ident .. =>
        match rangeOf s with
        | some (b, e) =>
          if spanContains b e errPos then
            let len := spanLen b e
            match acc with
            | none => some (s, len)
            | some (_, bl) => if len ≤ bl then some (s, len) else acc
          else acc
        | none => acc
      | .node _ k _ =>
        let kt := kindTail k
        let isTermLike :=
          kt == "app" || kt == "paren" || kt == "proj" || kt == "num" || kt == "str" ||
          kt.startsWith "term"
        if isTermLike then
          match rangeOf s with
          | some (b, e) =>
            if spanContains b e errPos then
              let len := spanLen b e
              match acc with
              | none => some (s, len)
              | some (_, bl) => if len ≤ bl then some (s, len) else acc
            else acc
          | none => acc
        else acc
    s.getArgs.foldl (fun a c => visit c a) acc'
  best := visit root none
  return best.map (·.1)

end Transport
