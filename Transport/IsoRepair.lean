import Transport.Census
import Transport.Text

/-! Type-directed edits from Lean's per-command information trees. -/
namespace Transport
open Lean Elab Meta

structure IsoRepair where
  strategy : String
  b : String.Pos.Raw
  e : String.Pos.Raw
  new : String

/-- Compare both endpoints before descending through a covariant argument.
The other arguments, including an unchanged exception type, must agree. -/
private partial def isoMap? (a b old new : Expr) (fn : String) : MetaM (Option String) := do
  if ← withoutModifyingState do return (← isDefEq a old) && (← isDefEq b new) then
    return some fn
  for (name, arity, index, mapper) in [
      (``Option, 1, 0, "Option.map"), (``List, 1, 0, "List.map"),
      (``Array, 1, 0, "Array.map"), (``Except, 2, 1, "Except.map"),
      (``Except, 2, 0, "Except.mapError")] do
    unless a.isAppOfArity name arity && b.isAppOfArity name arity do continue
    let xs := a.getAppArgs
    let ys := b.getAppArgs
    if arity == 2 then
      if !(← isDefEq xs[1-index]! ys[1-index]!) then continue
    if let some f ← isoMap? xs[index]! ys[index]! old new fn then
      return some s!"({mapper} {f})"
  return none

private def isoSite? (isos : Array IsoSpec) (actual expected : Expr)
    (src : String) (b e : String.Pos.Raw) : MetaM (Option IsoRepair) := do
  if actual.hasExprMVar || expected.hasExprMVar || (← isDefEq actual expected) then return none
  for iso in isos do
    try
      let old ← mkConstWithFreshMVarLevels (← resolveGlobalConstNoOverloadCore iso.oldType.toName)
      let new ← mkConstWithFreshMVarLevels (← resolveGlobalConstNoOverloadCore iso.newType.toName)
      for (fromTy, toTy, fn, dir) in
          [(old, new, iso.embed, "embed"), (new, old, iso.proj, "proj")] do
        if let some f ← isoMap? actual expected fromTy toTy fn then
          return some { strategy := s!"iso-{dir}:{f}", b, e, new := s!"({f} ({slice src b e}))" }
    catch _ => continue -- The named representation may be out of scope in this module.
  return none

/-- Use the actual applied projection for dot syntax, not its field token.
Recovery terms may be incomplete. Leave those sites to other strategies. -/
def isoRepairs (isos : Array IsoSpec) (src : String) (trees : Array InfoTree)
    (positions : Array String.Pos.Raw) : IO (Array IsoRepair) := do
  let mut result := #[]
  for tree in trees do
    let sites ← tree.collectTermInfoM fun ctx ti => do
      let some (b, e) := rangeOf ti.stx | return none
      unless positions.any (spanContains b e) do return none
      let some ty := ti.expectedType? | return none
      if ti.isBinder || ti.expr.hasSorry || kindTail ti.stx.getKind == "identProj" then return none
      try
        ti.runMetaM ctx do
          let actual ← instantiateMVars (← inferType ti.expr)
          isoSite? isos actual (← instantiateMVars ty) src b e
      catch _ => return none
    result := result ++ sites.toArray
  return result.qsort fun a b => spanLen a.b a.e < spanLen b.b b.e

end Transport
