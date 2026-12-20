module
public import Transport.LiftDef

/-! # Cross-representation record derivation -/

namespace Transport.BNF
open Lean Meta Elab Command Parametricity
public meta section

private structure Field where
  name : Name
  ty : String
  type : Expr
  erased : Bool
  propValue : Bool
  trivial : Bool
  deriving Inhabited

private structure Domain where
  predicate : String
  exactRange : Bool
  sound : Bool
  deriving Inhabited

private structure MatchField where
  src : Nat
  dst : Nat
  left : String
  right : String
  rel : String
  valid : Option Domain
  leftUnique : Bool
  rightUnique : Bool
  leftTotal : Bool
  encode : Bool
  decode : Bool
  deriving Inhabited

private def render (e : Expr) (explicitArgs := false) : MetaM String := do
  withOptions (fun o => pp.explicit.set (pp.fullNames.set o true) explicitArgs) do
    return "(" ++ (← ppExpr e).pretty 100000 ++ ")"

private def fields (n : Name) (base : String) : MetaM (Array Field) := do
  let env ← getEnv
  unless isStructure env n do throwError "'{n}' is not a structure"
  let c := getStructureCtor env n
  if c.numParams != 0 then throwError "expected a closed representation type, got '{n}'"
  let fs := getStructureFields env n
  let rec visit (i : Nat) (ty : Expr) (acc : Array Field) : MetaM (Array Field) := do
    if h : i < fs.size then
      let .forallE _ d b _ := ty | throwError "invalid field telescope"
      let proof ← isProp d
      if !proof && d.hasFVar then throwError "dependent data field '{fs[i]}' requires a custom relation"
      let f : Field := {
        name := fs[i], ty := ← render d, type := d, erased := proof || d.isProp, propValue := d.isProp,
        trivial := d.isProp || proof && (← isDefEq d (mkConst ``True)) }
      withLocalDeclD (Name.mkSimple s!"{base}{i}") d fun x =>
        visit (i+1) (b.instantiate1 x) (acc.push f)
    else return acc
  termination_by fs.size - i
  visit 0 c.type #[]

-- Valid is an input of DomainRightTotal, so ordinary instance search with
-- an unknown predicate is stuck. Propose concrete predicates from the
-- instance index, then recheck the complete instance with the standard solver.
private def validity (r b : Expr) : MetaM (Option Domain) := do
  if (← synthInstance? (← mkAppM ``RightTotal #[r])).isSome then return none
  let v ← mkFreshExprMVar (← mkArrow b (mkSort .zero))
  let goal ← mkAppM ``DomainRightTotal #[r,v]
  for cand in (← Meta.SynthInstance.getInstances goal).reverse do
    let save ← saveState
    let (_,_,ty) ← forallMetaTelescope (← inferType cand.val)
    if ← isDefEq ty goal then
      let pred ← instantiateMVars v
      if !pred.hasMVar && (← synthInstance? (← instantiateMVars goal)).isSome then
        let sound ← synthInstance? (← mkAppM ``RelImpliesValid #[r,pred])
        return some ⟨← render pred true, false, sound.isSome⟩
    save.restore
  return some ⟨s!"(Rel.codom {← render r true})", true, true⟩

-- A field containing a proposition is data, unlike a proof field.
-- Erasure admits a representative, but it loses uniqueness on that side.
private def Field.fill (f : Field) : String := if f.propValue then "True" else "True.intro"

private def matchFields (a b : Name) (xs ys : Array Field) (rename : Array (Name × Name)) :
    MetaM (Array MatchField) := do
  for (x,y) in rename do
    unless xs.any (·.name == x) && ys.any (·.name == y) &&
        (rename.filter (·.1 == x)).size == 1 do throwError "invalid field mapping '{x} ↦ {y}'"
  let mut pairs := #[]
  for x in xs, i in [:xs.size] do
    if x.erased then continue
    let name := ((rename.find? (·.1 == x.name)).map Prod.snd).getD x.name
    let some j := ys.findIdx? (fun y => y.name == name && !y.erased)
      | throwError "no matching data field for '{x.name}'"
    if pairs.any (fun (f : MatchField) => f.dst == j) then
      throwError "duplicate destination field '{name}'"
    let y := ys[j]!
    let r ← registeredRel x.type y.type
    let has := fun cls rel => do return (← synthInstance? (← mkAppM cls #[rel])).isSome
    pairs := pairs.push {
      src := i, dst := j, left := root (a ++ x.name), right := root (b ++ name),
      rel := ← render r true, valid := ← validity r y.type
      leftUnique := ← has ``LeftUnique r, rightUnique := ← has ``RightUnique r
      leftTotal := ← has ``LeftTotal r, encode := ← has ``HasG2a r
      decode := ← has ``HasG2b (← mkAppM ``Rel.inv #[r]) }
  if pairs.size != (ys.filter (!·.erased)).size then throwError "unmatched target data field"
  return pairs

private def tuple (xs : Array String) : String :=
  if xs.isEmpty then "True.intro" else if xs.size == 1 then xs[0]!
  else "⟨" ++ String.intercalate "," xs.toList ++ "⟩"

private def conj (xs : Array String) : String :=
  if xs.isEmpty then "True" else String.intercalate " ∧ " xs.toList

private def extract (h : String) (i size : Nat) :=
  h ++ String.join (List.replicate i ".2") ++ (if i+1 == size then "" else ".1")

private def telescope (fs : Array Field) (base : String) : String :=
  words <| (vars base fs.size).zipWith (fun x f => s!"({x} : {f.ty})") fs

private def deriveRecord (a b : Name) (rename : Array (Name × Name)) : CommandElabM Unit := do
  let (xs,ys,fs) ← liftTermElabM do
    let xs ← fields a "x"
    let ys ← fields b "y"
    return (xs,ys,← matchFields a b xs ys rename)
  let n := a.getString! ++ "_" ++ b.getString! ++ "_Rel"
  let r := (Name.mkSimple n).toString
  let old := root a
  let new := root b
  let env ← getEnv
  let ca := root (getStructureCtor env a).name
  let cb := root (getStructureCtor env b).name
  let rs := fs.map fun f => s!"{f.rel} ({f.left} x) ({f.right} y)"
  emit s!"@[parametric_rel] def {r} : Rel {old} {new} := fun x y => {conj rs}"
  for f in fs, i in [:fs.size] do
    let name := (Name.mkSimple (n ++ "_" ++ xs[f.src]!.name.getString!)).toString
    emit s!"@[parametric] theorem {name} : Rel.arr {r} {f.rel} {f.left} {f.right} :=
      fun x y h => {extract ("(show " ++ conj rs ++ " from h)") i fs.size}"

  let hx := vars "x" xs.size
  let hy := vars "y" ys.size
  let hs := vars "h" fs.size
  let premises := (fs.zipWith fun f h => s!"({h} : {f.rel} x{f.src} y{f.dst})") hs
  emit s!"@[parametric] theorem {r}_mk {telescope xs "x"} {telescope ys "y"} {words premises} :
    {r} {app ca hx} {app cb hy} := {tuple hs}"

  -- A permutation changes the calling convention. Keep the raw bridge
  -- above for search, and expose a curried bridge in source argument order.
  let simpleX := xs.all fun x => !x.erased || x.trivial
  let simpleY := ys.all fun y => !y.erased || y.trivial
  if simpleX && simpleY && !fs.isEmpty then
    let args := fs.map fun f => s!"y{f.dst}"
    let rightArgs := hy.zipWith (fun v y => if y.erased then y.fill else v) ys
    let leftArgs := hx.zipWith (fun v x => if x.erased then x.fill else v) xs
    let left := if xs.size == fs.size then ca else
      s!"(fun {words (fs.map fun f => s!"x{f.src}")} => {app ca leftArgs})"
    let right := if args == hy then cb else s!"(fun {words args} => {app cb rightArgs})"
    let intro := words (hs.map fun h => s!"_ _ {h}")
    emit s!"@[parametric] theorem {r}_mk_arr :
        {arrows (fs.map (·.rel)) r} {left} {right} := fun {intro} => {tuple hs}"

  for isLeft in #[true,false] do
    if (if isLeft then xs else ys).any (·.propValue) then continue
    if !(fs.all fun f => if isLeft then f.leftUnique else f.rightUnique) then continue
    let grade := if isLeft then "LeftUnique" else "RightUnique"
    let fn := if isLeft then "leftUnique" else "rightUnique"
    let (v,w) := if isLeft then ("a","b") else ("b","c")
    let mut proof := s!"constructor; intro a b c h k; cases {v}; cases {w}; unfold {r} at h k; "
    for f in fs, i in [:fs.size] do
      proof := proof ++ s!"cases {grade}.{fn} (R := {f.rel}) {extract "h" i fs.size} {extract "k" i fs.size}; "
    emit s!"instance {r}_{grade} : {grade} {r} := by {proof}rfl"

  let partials := fs.filter (·.valid.isSome)
  let valid := r ++ "_Valid"
  let guards := partials.map fun f => s!"{f.valid.get!.predicate} ({f.right} y)"
  let mut decode := ""
  for f in fs do
    let target := s!"({f.right} y)"
    let witness := if let some v := f.valid then
        let h := extract "hv" (partials.findIdx (fun (k : MatchField) => k.src == f.src)) partials.size
        if v.exactRange then h
        else s!"DomainRightTotal.domainRightTotal (R := {f.rel}) (Valid := {v.predicate}) {target} {h}"
      else s!"RightTotal.rightTotal (R := {f.rel}) {target}"
    decode := decode ++ s!"obtain ⟨x{f.src}, p{f.src}⟩ := {witness}; "
  let raw := hx.zipWith (fun v x => if x.erased then x.fill else v) xs
  let done := s!"exact ⟨{app ca raw},{tuple (fs.map fun f => s!"p{f.src}")}⟩"
  if simpleX then
    if partials.isEmpty then
      emit s!"instance {r}_RightTotal : RightTotal {r} := ⟨by intro y; {decode}{done}⟩"
    emit s!"abbrev {valid} (y : {new}) : Prop := {conj guards}"
    emit s!"instance {r}_domain : DomainRightTotal {r} {valid} :=
      ⟨by intro y hv; unfold {valid} at hv; {decode}{done}⟩"
    if partials.all (·.valid.get!.sound) then
      let mut proofs := #[]
      for f in fs, i in [:fs.size] do
        if let some v := f.valid then
          let h := extract "h" i fs.size
          proofs := proofs.push <| if v.exactRange then s!"⟨_,{h}⟩"
            else s!"RelImpliesValid.relImpliesValid (R := {f.rel}) (Valid := {v.predicate}) {h}"
      emit s!"instance {r}_valid : RelImpliesValid {r} {valid} :=
        ⟨by intro x y h; unfold {r} at h; exact {tuple proofs}⟩"
  else
    -- The guard states exactly the data and invariant obligations for
    -- reconstructing the source. It contains no old record or decoder.
    let data := fs.map fun f => s!"{f.rel} x{f.src} ({f.right} y)"
    emit s!"abbrev {valid} (y : {new}) : Prop := ∃ {telescope xs "x"}, {conj data}"
    emit s!"instance {r}_domain : DomainRightTotal {r} {valid} :=
      ⟨by rintro y ⟨{String.intercalate "," hx.toList},h⟩; exact ⟨{app ca hx},h⟩⟩"
    emit s!"instance {r}_valid : RelImpliesValid {r} {valid} :=
      ⟨by rintro ⟨{String.intercalate "," hx.toList}⟩ y h; exact {tuple (hx.push "h")}⟩"

  if simpleY && fs.all (·.leftTotal) then
    let mut encode := ""
    for f in fs do
      encode := encode ++ s!"obtain ⟨y{f.dst},p{f.src}⟩ := LeftTotal.leftTotal (R := {f.rel}) ({f.left} x); "
    let args := hy.zipWith (fun v y => if y.erased then y.fill else v) ys
    emit s!"instance {r}_LeftTotal : LeftTotal {r} := ⟨by intro x; {encode}exact ⟨{app cb args},{tuple (fs.map fun f => s!"p{f.src}")}⟩⟩"

  if simpleY && fs.all (·.encode) then
    let mut args := ys.map Field.fill
    for f in fs do args := args.set! f.dst s!"((inferInstance : (HasG2a {f.rel})).map ({f.left} x))"
    let proofs := fs.map fun f => s!"((inferInstance : (HasG2a {f.rel})).g2a _ _ rfl)"
    emit s!"instance {r}_encode : HasG2a {r} where
      map x := {app cb args}
      g2a x y h := by subst y; exact {tuple proofs}"
  if simpleX && !xs.any (·.propValue) && fs.all (·.decode) then
    let mut args := xs.map Field.fill
    let mut proof := "cases x; unfold Rel.inv " ++ r ++ " at h; "
    for f in fs, i in [:fs.size] do
      let m := s!"(inferInstance : (HasG2b (Rel.inv {f.rel})))"
      args := args.set! f.src s!"({m}.map ({f.right} y))"
      proof := proof ++ s!"cases Eq.symm ({m}.g2b _ _ {extract "h" i fs.size}); "
    emit s!"instance {r}_decode : HasG2b (Rel.inv {r}) where
      map y := {app ca args}
      g2b y x h := by {proof}rfl"

syntax (name := deriveTransport) "#derive_transport " ident ident
  (" via " "[" (ident " ↦ " ident),* "]")? : command

elab_rules : command
  | `(#derive_transport $a:ident $b:ident $[via [$[$xs:ident ↦ $ys:ident],*]]?) => do
    let a ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    let b ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let rename := (xs.getD #[]).zipWith (fun x y => (x.getId,y.getId)) (ys.getD #[])
    deriveRecord a b rename

/-- Pair the same constructors or destructors under a chosen configuration.
    Use the inferred relation for ordinary lifts, or pass the configuration
    to #lift_def to specialize a fold or corecursor at elaboration time. -/
private def deriveConfig (a b c : Name) : CommandElabM Unit := do
  let ty := (← getConstInfo c).type
  let r := (Name.mkSimple (a.getString! ++ "_" ++ b.getString! ++ "_Rel")).toString
  let config := root c
  let sig := s!"Rel {root a} {root b}"
  if ty.isAppOf ``PartialGaloisConn then
    let args := ty.getAppArgs
    let (e,d) ← liftTermElabM do return (← render args[4]! true, ← render args[5]! true)
    emit s!"@[parametric_rel] def {r} : {sig} := galoisRel Eq Eq {d}"
    emit s!"instance {r}_retraction : PartialRetraction {r} {e} {d} :=
      PartialGaloisConn.retraction {config}"
    return
  let co := ty.isAppOf ``CoalgConfig
  unless co || ty.isAppOf ``AlgConfig do
    throwError "expected AlgConfig, CoalgConfig, or a partial Galois connection at equality"
  let ns := if co then "Transport.CoalgConfig" else "Transport.AlgConfig"
  let f := s!"({ns}.forward {config})"
  let g := s!"({ns}.backward {config})"
  emit s!"@[parametric_rel] abbrev {r} : {sig} := Rel.graph {f}"
  emit s!"instance {r}_rightTotal : RightTotal {r} :=
    ⟨fun y => ⟨{g} y, {ns}.forward_backward {config} y⟩⟩"
  emit s!"instance {r}_leftUnique : LeftUnique {r} :=
    ⟨fun x y _ h k => ({ns}.backward_forward {config} x).symm.trans
      ((congrArg {g} (Eq.trans h (Eq.symm k))).trans ({ns}.backward_forward {config} y))⟩"
  emit s!"instance {r}_inverse : HasG2b (Rel.inv {r}) where
    map := {g}
    g2b y x h := by change {f} x = y at h; subst y; exact {ns}.backward_forward {config} x"

syntax (name := deriveConfigCmd) "#derive_transport " ident ident " via " ident : command

elab_rules : command
  | `(#derive_transport $a:ident $b:ident via $c:ident) => do
    let a ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    let b ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    deriveConfig a b c


end
end Transport.BNF
