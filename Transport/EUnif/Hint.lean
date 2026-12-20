module
public import Transport.Parametricity
public meta import Lean

/-! Scoped, discrimination-tree indexed equational hints. The key describes the left
endpoint with the theorem parameters replaced by wildcards. Lookups try both orientations. -/

namespace Transport.EUnif
public meta section
open Lean Meta

structure Hint where
  name : Name
  recursive : Bool
  deriving BEq, Inhabited

initialize hintExt : SimpleScopedEnvExtension (Array DiscrTree.Key × Hint) (DiscrTree Hint) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun tree (path, hint) => tree.insertKeyValue path hint
  }

syntax (name := eunif_hint) "eunif_hint" (&"local_rec")? : attr
syntax (name := eunif_hint_rec) "eunif_hint_rec" : attr

private def addHint (name : Name) (recursive : Bool) (kind : AttributeKind) : CoreM Unit := do
  let path ← MetaM.run' do
    let (_, _, target) ← forallMetaTelescope (← getConstInfo name).type
    unless target.isAppOfArity ``Eq 3 || target.isAppOfArity ``Iff 2 do
      throwError "expected an equality or equivalence as the conclusion of '{name}'"
    withReducibleAndInstances <| DiscrTree.mkPath target.appFn!.appArg!
  hintExt.add (path, { name, recursive }) kind

initialize registerBuiltinAttribute {
  name := `eunif_hint
  descr := "Equational unification hint. Add local_rec to enable bounded recursion."
  add := fun name stx kind => addHint name (!stx[1].isNone) kind
}

initialize registerBuiltinAttribute {
  name := `eunif_hint_rec
  descr := "Equational unification hint with bounded recursion"
  add := fun name _ kind => addHint name true kind
}
end
end Transport.EUnif
