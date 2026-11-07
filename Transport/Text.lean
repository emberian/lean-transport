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
    ((if ns.isAnonymous then n else ns ++ n).toString, kind)
  | none => (s!"{kind}@{line}", kind)

/-- Is `c` an identifier character (for whole-word renames)? -/
def identChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.' || c == '!' || c == '?'

/-- Whole-word replacement of `old` by `new` (word = maximal run of identifier characters). -/
def replaceWord (s old new : String) : String := Id.run do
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

end Transport
