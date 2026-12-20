module
public import Transport.DeriveTransport

namespace Transport.BNF
open Lean Meta Elab Command Parametricity
@[expose] public section

theorem graphComp {A : Type u} {B : Type v} {C : Type w} (f : A → B) (g : B → C) :
    Rel.sub (Rel.comp (Rel.graph f) (Rel.graph g)) (Rel.graph (g ∘ f)) := by
  rintro x y ⟨z, h, k⟩
  change f x = z at h
  subst z
  exact k

end

public meta section

private def Plan.deriveLaws (p : Plan) : CommandElabM Unit := do
  let n := root p.name
  let a := p.params ["A"]
  let ab := p.params ["A","B"]
  let rs := vars "R" p.k
  let ss := vars "S" p.k
  let inv := inverses p.k
  let args := p.bind "R" "A" "B"
  let r := p.rel rs .self
  let eq := p.rel (equalities p.k) .self
  let t := p.rel inv .self
  let sub := fun f => words (rs.map fun x => s!"({f} (R := {x}))")
  emit s!"theorem {n}.rel_eq {a} : {eq} = Eq := extRel {n}.rel_same
    (by rintro x _ rfl; exact {n}.rel_diagonal x)"
  emit s!"theorem {n}.rel_inv {ab} {args} : Rel.inv {r} = {t} :=
    extRel (fun _ _ h => {n}.rel_flip {words rs} _ _ h)
      (fun _ _ h => {n}.rel_flip {words inv} _ _ h)"
  emit s!"theorem {n}.rel_comp {p.params ["A","B","C"]} {args} {p.bind "S" "B" "C"} :
      {p.rel (composites p.k) .self} = Rel.comp {r} {p.rel ss .self} :=
    extRel ({n}.rel_split {words (rs ++ ss)})
      (fun _ _ ⟨_,h,k⟩ => {n}.rel_join {words (rs ++ ss)} _ _ h _ k)"
  let grade := fun g =>
    let ins := words (rs.map fun x => s!"[{g} {x}]")
    s!"instance {n}.inst{g} {ab} {p.bind "R" "A" "B" false true} {ins} : {g} {r} := "
  if p.k == 0 then
    for g in #["LeftTotal","RightTotal","LeftUnique","RightUnique"] do
      emit <| grade g ++ s!"by rw [{n}.rel_eq]; infer_instance"
    let f := root p.mapName
    emit s!"theorem {n}.map_id : {f} = id :=
      funext fun x => Eq.symm ({n}.rel_same _ _ ({n}.map_related x))"
    emit s!"theorem {n}.map_comp : {f} = {f} ∘ {f} := by rw [{n}.map_id]; rfl"
    emit s!"theorem {n}.rel_graph : {r} = Rel.graph {f} := by rw [{n}.map_id, {n}.rel_eq]; rfl"
    emit s!"instance {n}.instHasG2a : HasG2a {r} :=
      ⟨id,fun _ _ h => h ▸ {n}.rel_diagonal _⟩"
    emit s!"instance {n}.instHasG2bInv : HasG2b (Rel.inv {r}) :=
      ⟨id,fun _ _ h => Eq.symm ({n}.rel_same _ _ h)⟩"
    return
  emit <| grade "LeftTotal" ++ s!"by
    constructor
    intro x
    have h := {n}.rel_mono {sub "subOfTotal"} _ _ ({n}.rel_diagonal x)
    rw [{n}.rel_comp, ← {n}.rel_inv] at h
    obtain ⟨y,h,_⟩ := h
    exact ⟨y,h⟩"
  emit <| grade "LeftUnique" ++ s!"by
    constructor
    intro x y z h k
    have e : Rel.comp {r} (Rel.inv {r}) x y := ⟨z,h,k⟩
    rw [{n}.rel_inv, ← {n}.rel_comp] at e
    exact {n}.rel_same _ _ ({n}.rel_mono {sub "subOfUnique"} _ _ e)"
  emit <| grade "RightTotal" ++ s!"by
    have h : LeftTotal (Rel.inv {r}) := by rw [{n}.rel_inv]; infer_instance
    exact ⟨h.leftTotal⟩"
  emit <| grade "RightUnique" ++ s!"by
    have h : LeftUnique (Rel.inv {r}) := by rw [{n}.rel_inv]; infer_instance
    exact ⟨fun _ _ _ u v => h.leftUnique u v⟩"
  let fs := vars "f" p.k
  let f := p.mapper fs .self
  let grp := p.rel (graphs fs) .self
  emit s!"theorem {n}.rel_graph {ab} {p.bind "f" "A" "B" true} :
      {grp} = Rel.graph {f} :=
    extRel (fun x y h => RightUnique.rightUnique (R := {grp}) ({n}.map_related {words fs} x) h)
      (by intro x y h; change {f} x = y at h; subst y; exact {n}.map_related {words fs} x)"
  let ids := (vars "A" p.k).map fun x => s!"(@id {x})"
  emit s!"theorem {n}.map_id {a} : {p.mapper ids .self} = id :=
    funext fun x => Eq.symm ({n}.rel_same _ _ ({n}.map_related {words ids} x))"
  let gs := vars "g" p.k
  let gf := (Array.range p.k).map fun i => s!"(g{i} ∘ f{i})"
  emit s!"theorem {n}.map_comp {p.params ["A","B","C"]} {p.bind "f" "A" "B" true} {p.bind "g" "B" "C" true} :
      {p.mapper gf .self} = {p.mapper gs .self} ∘ {f} := by
    funext x
    have h : {p.rel (graphs gf) .self} x ({p.mapper gs .self} ({f} x)) := by
      apply {n}.rel_mono {words ((Array.range p.k).map fun i => s!"(graphComp f{i} g{i})")} _ _
      exact {n}.rel_join {words (graphs fs ++ graphs gs)} _ _ ({n}.map_related {words fs} x) _ ({n}.map_related {words gs} _)
    rw [{n}.rel_graph] at h
    exact h"
  let maps := (vars "m" p.k).map fun x => s!"({x}.map)"
  let ins := fun g xs => words ((vars "m" p.k).zipWith (fun m r => s!"[{m} : {g} {r}]") xs)
  let binders := ab ++ " " ++ p.bind "R" "A" "B" false true
  emit s!"instance {n}.instHasG2a {binders} {ins "HasG2a" rs} : HasG2a {r} where
    map := {p.mapper maps .self}
    g2a x y h := by
      subst y
      exact {n}.rel_mono {words ((vars "m" p.k).map fun m => s!"(show Rel.sub (Rel.graph {m}.map) _ from {m}.g2a)")} _ _ ({n}.map_related {words maps} x)"
  emit s!"instance {n}.instHasG2bInv {binders} {ins "HasG2b" inv} : HasG2b (Rel.inv {r}) where
    map := {p.mapper maps .self}
    g2b y x h := by
      rw [{n}.rel_inv] at h
      have h' : {p.rel (graphs maps) .self} y x :=
        {n}.rel_mono {words ((vars "m" p.k).map fun m => s!"(show Rel.sub _ (Rel.graph {m}.map) from {m}.g2b)")} _ _ h
      rw [{n}.rel_graph] at h'
      exact h'"

private def Plan.bridges (p : Plan) : CommandElabM Unit := do
  let rs := vars "R" p.k
  let bind := p.params ["A","B"] ++ " " ++ p.bind "R" "A" "B"
  let r := p.rel rs .self
  for c in p.families[0]!.ctors do
    let xs := vars "x" c.fields.size
    let hs := vars "h" c.fields.size
    let fields := c.fields.map (p.rel rs · true)
    let ctor := fun a => app ("@" ++ root c.name) (vars a p.k)
    let mut witnesses := #[]
    for f in c.fields, h in hs do
      let ty := p.rel rs f
      let mut rules := #[]
      if ty.contains (root ``Pair) then rules := rules.push "pair_eq"
      if ty.contains (root ``VectorRel) then rules := rules.push "vector_eq"
      let mut w := h
      let mut field := f
      let mut i := 0
      while let .fn _ b := field do
        if !b.recursive then break
        w := s!"{w} i{i} i{i} rfl"
        i := i+1
        field := b
      if !rules.isEmpty then w := s!"(by simpa only [{String.intercalate ", " rules.toList}] using {w})"
      if i > 0 then w := s!"(fun {words (vars "i" i)} => {w})"
      witnesses := witnesses.push w
    let mut proof := s!"exact {app ("." ++ (Name.mkSimple c.name.getString!).toString) witnesses}"
    if !xs.isEmpty then
      let args := xs.zipWith (fun x h => s!"{x} _ {h}") hs
      proof := "intro " ++ words args ++ "; " ++ proof
    emit s!"@[parametric] theorem {root c.name}_rel {bind} :
      {arrows fields r} {ctor "A"} {ctor "B"} := by {proof}"
  let env ← getEnv
  if isStructure env p.name then
    let fields := p.families[0]!.ctors[0]!.fields
    for name in getStructureFields env p.name, field in fields, i in [:fields.size] do
      let proj := root (p.name ++ name)
      let tag := (Name.mkSimple p.families[0]!.ctors[0]!.name.getString!).toString
      emit s!"@[parametric] theorem {proj}_rel {bind} :
        Rel.arr {r} {p.rel rs field} (@{proj} {words (vars "A" p.k)}) (@{proj} {words (vars "B" p.k)}) := by
          intro x y h; cases h with | {tag} {words (vars "w" fields.size)} => exact w{i}"

private partial def ihRel (p : Plan) (s : Shape) : String :=
  match s with
  | .fn d b => s!"(Rel.arr (@Eq {d}) {ihRel p b})"
  | _ => "S" ++ toString (p.families.findIdx (·.shape == s))

private partial def ihProof (s : Shape) (v h : String) (i := 0) : String :=
  match s with
  | .fn _ b => s!"(by rintro i{i} _ rfl; exact {ihProof b s!"({v} i{i})" s!"({h} i{i})" (i+1)})"
  | _ => s!"({v} _ {h})"

/-- Nondependent relational elimination, including every auxiliary minor of
    a nested recursor. The branch relation includes both data and recursive results. -/
private def Plan.eliminator (p : Plan) (recursive : Bool) : CommandElabM Unit := do
  let name := p.name ++ (if recursive then `recOn else `casesOn)
  let families := if recursive then p.families else p.families.take 1
  let rs := vars "R" p.k
  let mut bind := p.params ["A","B"] ++ " " ++ p.bind "R" "A" "B"
  let mut minorRels := #[]
  let mut minors := #[]
  let mut args := #[]
  for f in families, i in [:families.size] do
    bind := bind ++ " {X" ++ toString i ++ " Y" ++ toString i ++ " : Type _}" ++
      s!" (S{i} : Rel X{i} Y{i})"
    for c in f.ctors do
      let j := minorRels.size
      let mut rels := c.fields.map (p.rel rs · false)
      let mut intro := vars "v" c.fields.size
      let mut applied := (vars "h" c.fields.size).map fun h => s!"_ _ {h}"
      if recursive then
        for t in c.fields, k in [:c.fields.size] do
          if t.recursive then
            rels := rels.push (ihRel p t)
            intro := intro.push s!"ih{k}"
            applied := applied.push s!"_ _ {ihProof t s!"ih{k}" s!"h{k}"}"
      minorRels := minorRels.push (arrows rels s!"S{i}")
      args := args.push s!"l{j} r{j} b{j}"
      let tag := (Name.mkSimple c.name.getString!).toString
      let proof := s!"| {tag} {words (vars "h" c.fields.size)} => exact b{j} {words applied}"
      if recursive then
        minors := minors.push s!"(by intro {words intro} _ w; cases w with {proof})"
      else minors := minors.push proof
  let heads := fun a x => words <| vars a p.k ++ ((vars x families.size).map fun t => s!"(fun _ => {t})")
  let el := fun a x => s!"(@{root name} {heads a x})"
  let rel := arrows (#[p.rel rs .self] ++ minorRels) "S0"
  let mut proof := s!"intro x y h {words args}; "
  if recursive then
    let mut motives := #[]
    for f in families, i in [:families.size] do
      let recName := if i == 0 then mkRecName p.name else (mkRecName p.name).appendIndexAfter i
      let fold := fun a x l => s!"(@{root recName} {heads a x} {words (vars l args.size)}"
      motives := motives.push s!"(fun a => ∀ b, {p.rel rs f.shape} a b → S{i} {fold "A" "X" "l"} a) {fold "B" "Y" "r"} b))"
    proof := proof ++ s!"exact @{root (mkRecName p.name)} {words (vars "A" p.k)} {words motives} {words minors} x y h"
  else proof := proof ++ "cases h with " ++ words minors
  emit s!"@[parametric] theorem {root name}_rel {bind} : {rel} {el "A" "X"} {el "B" "Y"} := by {proof}"

syntax (name := deriveBnf) "#derive_bnf " ident : command

elab_rules : command
  | `(#derive_bnf $t:ident) => do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
    let p ← liftTermElabM <| inspect n
    p.declare
    p.laws
    p.deriveLaws
    p.bridges
    p.eliminator false
    p.eliminator true

end
end Transport.BNF
