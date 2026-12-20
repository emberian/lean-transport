module
public import Transport.LiftDef
public import Transport.Search
public meta import Lean

/-!
# Indexed relators and judgment transport

`#derive_indexed_rel I` derives a constructor-by-constructor relation on
two fibres of an inductive family. Relations on the indices are checked
at every node, including leaves. Type parameters can change universes.

For judgments the last index is the output. A simulation chooses a related
output for every related input. Constructor preservation is essential:
even a bijection on states need not preserve the transition rules.
-/

namespace Transport.Indexed
open Lean Meta Elab Command BNF
open Parametricity
@[expose] public section

variable {A : Type u} {B : Type v} {C : Type w} {I J K : Type z}

/-- Pointwise lifting for tables whose domain depends on an earlier field.
    Domain equality is needed to construct the middle argument in composition. -/
def TableRel (R : Rel A B) (x : I → A) (y : J → B) : Prop :=
  I = J ∧ ∀ i j, HEq i j → R (x i) (y j)

variable {R S : Rel A B} {T : Rel B C} {x : I → A} {y : J → B} {z : K → C}

theorem TableRel.mono (h : Rel.sub R S) (p : TableRel R x y) : TableRel S x y :=
  ⟨p.1,fun i j e => h _ _ (p.2 i j e)⟩

theorem TableRel.inv (p : TableRel R x y) : TableRel R.inv y x :=
  ⟨p.1.symm,fun i j e => p.2 j i e.symm⟩

theorem TableRel.comp (p : TableRel R x y) (q : TableRel T y z) : TableRel (R.comp T) x z := by
  cases p.1
  exact ⟨q.1,fun i k e => ⟨_,p.2 i i (HEq.refl _),q.2 i k e⟩⟩

theorem TableRel.diag (x : I → A) : TableRel Eq x x :=
  ⟨rfl,fun _ _ h => congrArg x (eq_of_heq h)⟩

theorem TableRel.same {y : I → A} (p : TableRel Eq x y) : x = y :=
  funext fun i => p.2 i i (HEq.refl _)

end

public meta section

private def binder (x d : String) (implicitArg := true) :=
  if implicitArg then "{" ++ x ++ " : " ++ d ++ "}" else s!"({x} : {d})"

private def bindAll (xs ds : Array String) (implicitArg := true) :=
  words (xs.zipWith (fun x d => binder x d implicitArg) ds)

private def forallArgs (s body : String) :=
  if s.trimAscii.isEmpty then body else s!"∀ {s}, {body}"

private def implies (ps : Array String) (body : String) :=
  ps.foldr (fun p q => s!"{p} → {q}") body

private def render (e : Expr) : MetaM String := do
  withOptions (fun o => pp.fullNames.set (pp.proofs.set o true) true) do
    return "(" ++ (← ppExpr e).pretty 100000 ++ ")"

-- Open binders under stable local names, including inaccessible indices.
private partial def telescope {α : Type} (ty : Expr) (names : List String)
    (k : Array Expr → Expr → MetaM α) (xs : Array Expr := #[]) : MetaM α := do
  match names with
  | [] => k xs ty
  | x :: rest =>
    let .forallE _ d b _ := ty | throwError "invalid constructor telescope"
    withLocalDeclD (Name.mkSimple x) d fun v =>
      telescope (b.instantiate1 v) rest k (xs.push v)

private structure Field where
  ty : String
  recArgs : Option (Array String)
  slot : Option Nat
  table : Option Nat
  shape : Option Shape
  deriving Inhabited

private structure Branch where
  name : Name
  fields : Array Field
  result : Array String
  deriving Inhabited

private structure Family where
  name : Name
  params : Array String
  indices : Array String
  branches : Array Branch
  promoted : Nat
  judgment : Bool
  deriving Inhabited

private def slots (base : String) (n : Nat) := (vars base n).map (· ++ "Z")

private def inspectFamily (n : Name) : MetaM Family := do
  let info ← getConstInfoInduct n
  -- Lean promotes a leading block of invariant indices to parameters.
  let mut k := info.numParams
  if info.type.getForallBody.isProp then
    -- Keep type and operation parameters. Expose trailing state parameters
    -- as inputs even for a one-rule judgment such as Step x (next x).
    let mut ty := info.type
    k := 0
    for i in [:info.numParams] do
      if ty.bindingDomain!.isSort || ty.bindingDomain!.isForall then k := i+1
      ty := ty.bindingBody!
  else
    let mut ty := info.type
    k := 0
    while k < info.numParams && ty.bindingDomain!.isSort do
      k := k+1
      ty := ty.bindingBody!
  let promoted := info.numParams - k
  let m := info.numIndices + promoted
  unless info.all == [n] && m > 0 do
    throwError "expected one inductive family with at least one index"
  telescope info.type (slots "idxParam" k ++ slots "idxArg" m).toList fun args sort => do
    let judgment := sort.isProp
    let ps := args.take k
    let is := args.extract k
    let params ← ps.mapM fun p => do
      let d ← inferType p
      if d.isSort && d.sortLevel!.isSucc then
        return if d.sortLevel! == .succ .zero then "Type" else "Type _"
      unless judgment do throwError "data parameter {p} must be a type"
      render d
    let ds ← is.mapM inferType
    for d in ds do
      if judgment && is.any (fun i => d.containsFVar i.fvarId!) then
        throwError "index domain {d} depends on a previous index"
    let indices ← ds.mapM render
    let mut branches := #[]
    for c in info.ctors do
      let ci ← getConstInfoCtor c
      let ty ← inferType (mkAppN (mkConst c (info.levelParams.map Level.param)) ps)
      let branch ← telescope ty (slots "idxField" (ci.numFields + promoted)).toList fun xs result => do
        let args := fun e : Expr => (e.getAppArgs.extract k).mapM render
        let fields ← xs.mapM fun x => do
          let d ← inferType x
          let recArgs ← if d.isAppOf n then pure (some (← args d)) else pure none
          if recArgs.isNone && d.getUsedConstants.contains n then
            throwError "expected direct recursive fields, found {d}"
          let slot := (ps ++ ds).idxOf? d
          let table := if d.isForall && !d.bindingDomain!.hasLooseBVars &&
              !(ps.any (fun p => d.bindingDomain!.containsFVar p.fvarId!)) then
            ps.idxOf? d.bindingBody! else none
          let mut shape := none
          if !judgment && recArgs.isNone && slot.isNone && table.isNone && ps.any (fun p => d.containsFVar p.fvarId!) then
            shape := some (← shapeOf n ps d)
          return { ty := ← render d, recArgs, slot, table, shape : Field }
        return {name := c, fields, result := ← args result : Branch}
      branches := branches.push branch
    return {name := n, params, indices, branches, promoted, judgment}

private def Family.k (f : Family) := f.params.size
private def Family.m (f : Family) := f.indices.size
private def Family.count (f : Family) := f.k + f.m
private def Family.n (f : Family) := root f.name
private def Branch.tag (c : Branch) := (Name.mkSimple c.name.getString!).toString
private def Branch.size (c : Branch) := c.fields.size

private def instantiate (s : String) (base target : String) (n : Nat) : String :=
  ((slots base n).zip (vars target n)).foldl (fun t (x,y) => t.replace x y) s

private def Family.atParams (f : Family) (a s : String) := instantiate s "idxParam" a f.k
private def Family.atFields (f : Family) (c : Branch) (a x s : String) :=
  instantiate (f.atParams a s) "idxField" x c.size
private def Family.bind (f : Family) (a : String) :=
  bindAll (vars a f.k) (f.params.map (f.atParams a))
private def Family.domains (f : Family) (a : String) := f.indices.map (f.atParams a)
private def Family.indexBind (f : Family) (a i : String) :=
  bindAll (vars i f.m) ((f.domains a).map (instantiate · "idxArg" i f.m))

-- A later index can have a different type for every earlier index.
-- Put its prefix in a dependent pair so that composition still has an
-- ordinary existential middle witness. Independent positions stay plain.
private def Family.relDomains (f : Family) (a : String) :=
  let ds := f.domains a
  ds.mapIdx fun i d =>
    if !d.contains "idxArg" then d
    else ((slots "idxArg" i).zip (ds.take i)).foldr
      (fun (x,ty) body => s!"(Sigma fun {x} : {ty} => {body})") d

private def Family.indexAt (f : Family) (xs : Array String) (i : Nat) :=
  if !f.indices[i]!.contains "idxArg" then xs[i]!
  else (xs.take i).foldr (fun x rest => s!"⟨{x},{rest}⟩") xs[i]!

private def Family.fiber (f : Family) (a : String) (is : Array String) :=
  app ("@" ++ f.n) (vars a f.k ++ is)
private def Family.fields (f : Family) (c : Branch) (a x : String) (impl := true) :=
  bindAll (vars x c.size) (c.fields.map fun d => f.atFields c a x d.ty) impl
private def Family.ctor (f : Family) (c : Branch) (a x : String) :=
  app ("@" ++ root c.name) (vars a f.k ++ vars x c.size)

private def relations (xs ys : Array String) :=
  xs.zipWith (fun x y => s!"Transport.Parametricity.Rel {x} {y}") ys

private def Family.rels (f : Family) (r a b : String) (impl := true) :=
  bindAll (vars r f.count) (relations (vars a f.k ++ f.relDomains a) (vars b f.k ++ f.relDomains b)) impl

private def Family.endpt (f : Family) (a i x : String) :=
  f.indexBind a i ++ " " ++ binder x (f.fiber a (vars i f.m))

private def Family.fieldPlan (f : Family) : Plan :=
  { name := f.name, stem := f.name, k := f.k, types := f.params,
    families := #[], builtin := false, mapName := .anonymous }

private def Family.fieldRel (f : Family) (d : Field) (rel : String) :=
  if d.recArgs.isSome then rel
  else if let some i := d.slot then s!"R{i}"
  else if let some i := d.table then s!"(Transport.Indexed.TableRel R{i})"
  else if let some shape := d.shape then f.fieldPlan.rel (vars "R" f.k) shape
  else if d.ty.contains "idxField" then "HEq" else "Eq"

private def Family.indexTests (f : Family) (c : Branch) :=
  let left := c.result.map (f.atFields c "A" "x")
  let right := c.result.map (f.atFields c "B" "y")
  (Array.range f.m).map fun i =>
    s!"(R{f.k+i} {f.indexAt left i} {f.indexAt right i})"

private def Family.declareData (f : Family) : CommandElabM Unit := do
  let rs := words (vars "R" f.count)
  let bind := words #[f.bind "A", f.bind "B"]
  let indices := f.indexBind "A" "i" ++ " " ++
    f.indexBind "B" "j"
  let lhs := f.fiber "A" (vars "i" f.m)
  let rhs := f.fiber "B" (vars "j" f.m)
  let mut decl := s!"inductive {f.n}.Rel {bind} {f.rels "R" "A" "B" false} :
    ∀ {indices}, {lhs} → {rhs} → Prop where"
  let mut bridges := #[]
  let mut views := #[]
  let mut proofs := #[]
  for c in f.branches do
    let fs := f.fields c "A" "x" ++ " " ++ f.fields c "B" "y"
    let result := words #[f.ctor c "A" "x", f.ctor c "B" "y"]
    let ctor := fun rel =>
      let ps := c.fields.mapIdx fun i d => s!"({f.fieldRel d rel} x{i} y{i})"
      implies (ps ++ f.indexTests c) s!"{rel} {result}"
    decl := decl ++ s!"\n  | {c.tag} {fs} : {ctor ("Rel " ++ rs)}"
    let fields := c.fields.mapIdx fun i d => s!"({f.fieldRel d (f.n ++ ".Rel " ++ rs)} x{i} y{i})"
    let view := forallArgs (f.fields c "B" "y" false)
      (implies (fields ++ f.indexTests c) ("P " ++ f.ctor c "B" "y"))
    let fixed := words ((Array.range f.promoted).map fun i => s!"let x{i} := i{i};")
    let xs := (vars "x" c.size).extract f.promoted
    let lam := if xs.isEmpty then "" else s!"@fun {words xs} => "
    views := views.push s!"({fixed} {lam}{view})"
    let ps := vars "p" (c.size + f.m)
    proofs := proofs.push s!"| {c.tag} {words ps} => intro h; exact h {words (Array.replicate c.size "_")} {words ps}"
    bridges := bridges.push s!"@[parametric, zip_rule] theorem {root (c.name.appendAfter "_rel")}
        {bind} {f.rels "R" "A" "B"} {fs} : {ctor (f.n ++ ".Rel " ++ rs)} :=
        {f.n}.Rel.{c.tag}"
  emit ("set_option inductive.autoPromoteIndices false in\n" ++ decl)
  for b in bridges do emit b
  -- Eliminate from the left value by casesOn. Directly inverting the
  -- second relation in composition would require unifying arbitrary
  -- index computations (for example, two applications of Fin.succ).
  let i := vars "i" f.m
  let motive := "(fun " ++ words (Array.replicate (f.m - f.promoted + 1) "_") ++ " => Prop)"
  let view := app ("@" ++ f.n ++ ".casesOn") (vars "A" f.k ++ i.take f.promoted ++ #[motive] ++
      i.extract f.promoted ++ #["x"] ++ views)
  let cases := if proofs.isEmpty then "" else " with\n  " ++ String.intercalate "\n  " proofs.toList
  emit s!"theorem {f.n}.rel_cases {bind} {f.rels "R" "A" "B"} {f.endpt "A" "i" "x"}
      {f.endpt "B" "j" "y"} (t : {f.n}.Rel {rs} x y)
      (P : ∀ {f.indexBind "B" "j"}, {rhs} → Prop) : {view} → P y := by
    cases t{cases}"

private def Family.caseProof (f : Family) (c : Branch) (law : Law) : String := Id.run do
  let ps := vars "p" (c.size + f.m)
  let qs := vars "q" ps.size
  let mut args := #[]
  let mut ihs := #[]
  for p in ps, q in qs, i in [:ps.size] do
    let ih := s!"ih{i}"
    let mut term := ""
    if hi : i < c.size then
      let d := c.fields[i]
      if d.recArgs.isSome then
        ihs := ihs.push ih
        term := if law == .join then s!"({ih} {q})" else ih
      else if let some j := d.table then
        let t := "Transport.Indexed.TableRel"
        term := match law with
          | .mono => s!"({t}.mono h{j} {p})"
          | .flip => s!"({t}.inv {p})"
          | .join => s!"({t}.comp {p} {q})"
          | .diagonal => s!"({t}.diag _)"
          | _ => p
      else if let some shape := d.shape then
        term := law.field f.fieldPlan shape s!"x{i}" p q ih
      else if d.slot.isNone then
        let eq := f.fieldRel d ""
        term := match law with
          | .flip => s!"({eq}.symm {p})"
          | .join => s!"({eq}.trans {p} {q})"
          | .diagonal => if eq == "HEq" then "(HEq.refl _)" else "rfl"
          | _ => p
    if term == "" then
      let j := if i < c.size then c.fields[i]!.slot.get! else f.k + (i - c.size)
      term := match law with
        | .mono => s!"(h{j} _ _ {p})"
        | .join => s!"⟨_,{p},{q}⟩"
        | .diagonal => "rfl"
        | _ => p
    args := args.push term
  let mut ns := if law == .diagonal then (vars "x" c.size).extract f.promoted else ps
  let mut tag := if law == .diagonal then "@" ++ c.tag else c.tag
  if law == .join || (law != .diagonal && c.fields.any (·.shape.isSome)) then
    ns := vars "x" c.size ++ vars "y" c.size ++ ps
    tag := "@" ++ tag
  let start := s!"| {tag} {words (ns ++ ihs)} => "
  let middle := if law == .join then
      let goal := app (f.n ++ ".Rel") (composites f.count ++ #[f.ctor c "A" "x","v"])
      let intro := words (Array.replicate (f.m) "_")
      let hs := words (Array.replicate c.size "_" ++ qs)
      s!"refine {f.n}.rel_cases t (@fun {intro} v => {goal}) ?_; intro {hs}; "
    else ""
  return start ++ middle ++ s!"exact .{c.tag} {words args}"

private def Family.sameCase (f : Family) (c : Branch) : String := Id.run do
  let mut steps := #[]
  let mut ihs := #[]
  for d in c.fields, i in [:c.size] do
    let p := s!"p{i}"
    let eq := if d.recArgs.isSome then s!"eq_of_heq ih{i}"
      else if d.table.isSome then s!"Transport.Indexed.TableRel.same {p}"
      else if let some shape := d.shape then Law.same.field f.fieldPlan shape s!"x{i}" p "" ""
      else if f.fieldRel d "" == "HEq" then s!"eq_of_heq {p}" else p
    if d.recArgs.isSome then ihs := ihs.push s!"ih{i}"
    steps := steps.push s!"cases {eq};"
  let ns := vars "x" c.size ++ vars "y" c.size ++ vars "p" (c.size + f.m) ++ ihs
  return s!"| @{c.tag} {words ns} => {words steps} rfl"

-- Splitting over a common fibre needs no inverse or totality.
-- For function fields a pointwise existential need not supply a function.
private def Family.canSplit (f : Family) : Bool :=
  f.k > 0 && !f.indices.any (·.contains "idxParam") && f.branches.all fun c =>
    c.fields.all fun d => d.table.isNone && d.shape.isNone

private def Family.splitCase (f : Family) (c : Branch) : String := Id.run do
  let mut steps := #[]
  let mut ihs := #[]
  let mut mid := #[]
  let mut first := #[]
  let mut second := #[]
  for d in c.fields, i in [:c.size] do
    let recField := d.recArgs.isSome
    let payload := d.slot.any (· < f.k)
    if recField then ihs := ihs.push s!"ih{i}"
    if recField || payload then
      let pr := if recField then s!"ih{i}" else s!"p{i}"
      steps := steps.push s!"obtain ⟨m{i},l{i},r{i}⟩ := {pr};"
      mid := mid.push s!"m{i}"
      first := first.push s!"l{i}"
      second := second.push s!"r{i}"
    else
      let heq := f.fieldRel d "" == "HEq"
      steps := steps.push (if heq then s!"cases eq_of_heq p{i};" else s!"cases p{i};")
      mid := mid.push s!"x{i}"
      let refl := if heq then "(HEq.refl _)" else "rfl"
      first := first.push refl
      second := second.push refl
  let ns := vars "x" c.size ++ vars "y" c.size ++ vars "p" (c.size + f.m) ++ ihs
  let m := app ("@" ++ root c.name) (vars "B" f.k ++ mid)
  let idx := words (Array.replicate f.m "rfl")
  return s!"| @{c.tag} {words ns} => {words steps} exact ⟨{m}, .{c.tag} {words first} {idx}, .{c.tag} {words second} {idx}⟩"

private def Family.laws (f : Family) : CommandElabM Unit := do
  let a := f.bind "A"
  let ab := a ++ " " ++ f.bind "B"
  let r := f.rels "R" "A" "B"
  let x := f.endpt "A" "i" "x"
  let xy := x ++ " " ++ f.endpt "B" "j" "y"
  let rel := fun rs => app (f.n ++ ".Rel") rs
  let l := rel (vars "R" f.count)
  let hypotheses := words ((Array.range f.count).map fun i => s!"(h{i} : Rel.sub R{i} S{i})")
  let proof := fun law => if f.branches.isEmpty then "" else
    " with\n  " ++ String.intercalate "\n  " (f.branches.map (fun c => f.caseProof c law)).toList
  emit s!"theorem {f.n}.rel_mono {ab} {r} {f.rels "S" "A" "B"} {hypotheses} {xy}
      (p : {l} x y) : {rel (vars "S" f.count)} x y := by
    induction p{proof .mono}"
  emit s!"theorem {f.n}.rel_inv {ab} {r} {xy} (p : {l} x y) :
      {rel (inverses f.count)} y x := by
    induction p{proof .flip}"
  emit s!"theorem {f.n}.rel_comp {ab} {f.bind "C"} {r} {f.rels "S" "B" "C"}
      {xy} {f.endpt "C" "k" "z"} (p : {l} x y) (t : {rel (vars "S" f.count)} y z) :
      {rel (composites f.count)} x z := by
    induction p generalizing {words (vars "k" f.m)}{proof .join}"
  let eq := rel ((vars "A" f.k ++ f.relDomains "A").map (fun d => s!"(@Eq {d})"))
  emit s!"theorem {f.n}.rel_diag {a} {x} : {eq} x x := by
    induction x{proof .diagonal}"
  let casesOf := fun mk => if f.branches.isEmpty then "" else
    " with\n  " ++ String.intercalate "\n  " (f.branches.map mk).toList
  emit s!"theorem {f.n}.rel_heq {a} {x} {f.endpt "A" "j" "y"} (p : {eq} x y) : HEq x y := by
    induction p{casesOf f.sameCase}"
  let fiber := f.fiber "A" (vars "i" f.m)
  let is := f.indexBind "A" "i"
  emit s!"theorem {f.n}.rel_eq {a} {is} :
      (fun x y : {fiber} => {eq} x y) = Eq :=
    extRel (fun _ _ p => eq_of_heq ({f.n}.rel_heq p))
      (by rintro x _ rfl; exact {f.n}.rel_diag)"
  if f.canSplit then
    let idx := (f.relDomains "A").map fun d => s!"(@Eq {d})"
    let rs := bindAll (vars "R" f.k) (relations (vars "A" f.k) (vars "B" f.k)) false
    let ss := bindAll (vars "S" f.k) (relations (vars "B" f.k) (vars "C" f.k)) false
    emit s!"theorem {f.n}.rel_split {ab} {f.bind "C"} {rs} {ss} {x} {f.endpt "C" "k" "z"}
        (p : {rel (composites f.k ++ idx)} x z) :
        ∃ y : {f.fiber "B" (vars "i" f.m)}, {rel (vars "R" f.k ++ idx)} x y ∧
          {rel (vars "S" f.k ++ idx)} y z := by
      induction p{casesOf f.splitCase}"
  for j in [:f.m] do
    let name := if f.m == 1 then "rel_index" else s!"rel_index{j}"
    emit s!"theorem {f.n}.{name} {ab} {r} {xy} (p : {l} x y) :
        R{f.k+j} {f.indexAt (vars "i" f.m) j} {f.indexAt (vars "j" f.m) j} := by
      cases p <;> assumption"

private def comma (xs : Array String) := String.intercalate ", " xs.toList

private def tests (rs xs ys : Array String) :=
  rs.mapIdx fun i r => s!"({r} {xs[i]!} {ys[i]!})"

-- Proof irrelevance rules out comparing derivation trees by inspecting
-- proofs. Relate *valid judgments* instead, retaining both derivations.
private def Family.judgmentRel (f : Family) : CommandElabM Unit := do
  let a := f.bind "A"
  let ab := a ++ " " ++ f.bind "B"
  let rs := vars "R" f.m
  let ss := vars "S" f.m
  let xs := vars "i" f.m
  let ys := vars "j" f.m
  let zs := vars "k" f.m
  let r := bindAll rs (relations (f.domains "A") (f.domains "B"))
  let s := bindAll ss (relations (f.domains "B") (f.domains "C"))
  let x := bindAll xs (f.domains "A")
  let xy := x ++ " " ++ bindAll ys (f.domains "B")
  let rel := fun l h t i j => app ("@" ++ f.n ++ ".Rel") (vars l f.k ++ vars h f.k ++ t ++ i ++ j)
  let pair := rel "A" "B" rs xs ys
  let intro := fun l h ps => "⟨" ++ comma (#[l,h] ++ ps) ++ "⟩"
  let ps := vars "p" f.m
  let qs := vars "q" f.m
  let js := Array.range f.m
  let props := #[f.fiber "A" xs,f.fiber "B" ys] ++ tests rs xs ys
  emit s!"def {f.n}.Rel {ab} {bindAll rs (relations (f.domains "A") (f.domains "B")) false}
      {bindAll xs (f.domains "A") false} {bindAll ys (f.domains "B") false} : Prop :=
    {String.intercalate " ∧ " props.toList}"
  let sub := words (js.map fun j => s!"(h{j} : Rel.sub R{j} S{j})")
  emit s!"theorem {f.n}.rel_mono {ab} {r} {bindAll ss (relations (f.domains "A") (f.domains "B"))}
      {sub} {xy} : {pair} → {rel "A" "B" ss xs ys} := by
    rintro {intro "p" "q" ps}
    exact {intro "p" "q" (js.map fun i => s!"h{i} _ _ p{i}")}"
  emit s!"theorem {f.n}.rel_inv {ab} {r} {xy} : {pair} → {rel "B" "A" (inverses f.m) ys xs} := by
    rintro {intro "p" "q" ps}
    exact {intro "q" "p" ps}"
  let eq := (f.domains "A").map fun d => s!"(@Eq {d})"
  emit s!"theorem {f.n}.rel_diag {a} {x} (p : {f.fiber "A" xs}) :
      {rel "A" "A" eq xs xs} := {intro "p" "p" (Array.replicate f.m "rfl")}"
  emit s!"theorem {f.n}.rel_comp {ab} {f.bind "C"} {r} {s} {xy} {bindAll zs (f.domains "C")} :
      {pair} → {rel "B" "C" ss ys zs} → {rel "A" "C" (composites f.m) xs zs} := by
    rintro {intro "p" "_" ps} {intro "_" "q" qs}
    exact {intro "p" "q" (js.map fun i => s!"⟨_,p{i},q{i}⟩")}"
  for c in f.branches do
    let left := c.result.map (f.atFields c "A" "x")
    let right := c.result.map (f.atFields c "B" "y")
    let hs := bindAll ps (tests rs left right) false
    emit s!"@[parametric, zip_rule] theorem {root (c.name.appendAfter "_rel")} {ab} {r}
      {f.fields c "A" "x"} {f.fields c "B" "y"} {hs} : {rel "A" "B" rs left right} :=
      {intro (f.ctor c "A" "x") (f.ctor c "B" "y") ps}"

-- Compile the source recursor's minors into simulation obligations.
-- Q can be a different judgment, including one with different index types.
private def Family.deriveJudgment (f : Family) : CommandElabM Unit := do
  let a := f.bind "A"
  let ab := a ++ " " ++ f.bind "B"
  let ds := f.domains "A"
  let ts := vars "Y" f.m
  let xs := vars "i" f.m
  let ys := vars "j" f.m
  let rs := vars "R" f.m
  let args := vars "A" f.k
  let k := f.m - 1
  let hdr := words #[a,bindAll ts (Array.replicate f.m "Type _"),bindAll rs (relations ds ts) false,
    binder "Q" (implies ts "Prop") false]
  let target := forallArgs (bindAll (ys.take k) (ts.take k) false)
    (implies ((tests rs xs ys).take k) s!"∃ j{k}, Q {words ys} ∧ R{k} i{k} j{k}")
  emit s!"def {f.n}.Sim {hdr} {bindAll xs ds false} : Prop := {target}"
  let sim := fun is => app ("@" ++ f.n ++ ".Sim") (args ++ ts ++ rs ++ #["Q"] ++ is)
  -- A source judgment may itself have a constructor called mk.
  let mut ctor := "mk"
  for _ in [:f.branches.size] do
    if !f.branches.any (·.tag == ctor) then break
    ctor := ctor ++ "_"
  let mut decl := s!"class {f.n}.Rules {hdr} : Prop where\n  {ctor} ::"
  let mut cases := #[]
  for c in f.branches do
    let mut pre := #[]
    let mut ihs := #[]
    for d in c.fields, j in [:c.size] do
      if let some is := d.recArgs then
        pre := pre.push (sim (is.map (f.atFields c "A" "x")))
        ihs := ihs.push s!"ih{j}"
    let rule := forallArgs (f.fields c "A" "x" false)
      (implies pre (sim (c.result.map (f.atFields c "A" "x"))))
    decl := decl ++ s!"\n  {c.tag} : {rule}"
    let ns := words ((vars "x" c.size).extract f.promoted ++ ihs)
    let fixed := words (vars "i" f.promoted)
    cases := cases.push s!"| @{c.tag} {ns} => exact rules.{c.tag} {fixed} {ns}"
  emit decl
  let rules := fun a d rs q => app ("@" ++ f.n ++ ".Rules") (vars a f.k ++ d ++ rs ++ #[q])
  let generic := rules "A" ts rs "Q"
  let branches := if cases.isEmpty then "" else " with\n  " ++ String.intercalate "\n  " cases.toList
  let source := f.fiber "A" xs
  let inputs := bindAll xs ds
  emit s!"theorem {f.n}.rel_sim {hdr} [rules : {generic}] {inputs}
      (p : {source}) : {sim xs} := by
    induction p{branches}"
  let simProof := app ("@" ++ f.n ++ ".rel_sim") (args ++ ts ++ rs ++ #["Q","rules"] ++ xs ++ #["p"])
  let ps := vars "p" f.m
  let inc := words ((Array.range k).map fun i => s!"[LeftTotal R{i}]")
  let obtain := words ((Array.range k).map fun i =>
    s!"obtain ⟨j{i},p{i}⟩ := LeftTotal.leftTotal (R := R{i}) i{i};")
  let all := String.intercalate " ∧ " (tests rs xs ys).toList
  if k > 0 then
    emit s!"theorem {f.n}.rel_total {hdr} [rules : {generic}] {inc} {inputs} (p : {source}) :
        ∃ {words ys}, Q {words ys} ∧ {all} := by
      {obtain} obtain ⟨j{k},q,p{k}⟩ := {app simProof (ys.take k ++ ps.take k)}
      exact ⟨{comma (ys ++ #["q"] ++ ps)}⟩"
  emit s!"theorem {f.n}.rel_forward {hdr} [rules : {generic}] [RightUnique R{k}]
      {inputs} {bindAll ys ts} {bindAll ps (tests rs xs ys) false} (p : {source}) :
      Q {words ys} := by
    obtain ⟨j,q,h⟩ := {app simProof (ys.take k ++ ps.take k)}
    cases RightUnique.rightUnique (R := R{k}) h p{k}
    exact q"
  let bs := f.domains "B"
  let r := bindAll rs (relations ds bs)
  let left := f.fiber "A" #[]
  let right := f.fiber "B" #[]
  let one := rules "A" bs rs right
  let two := rules "B" ds (inverses f.m) left
  let fw := fun a ts rs q h xs ys => app ("@" ++ f.n ++ ".rel_forward")
    (vars a f.k ++ ts ++ rs ++ #[q,h,"_"] ++ xs ++ ys ++ ps)
  let ips := bindAll ps (tests rs xs ys) false
  emit s!"@[parametric] theorem {f.n}.rel_imp {ab} {r} [h : {one}] [RightUnique R{k}]
      {inputs} {bindAll ys bs} {ips} : PropImp {source} {f.fiber "B" ys} :=
    {fw "A" bs rs right "h" xs ys}"
  emit s!"@[parametric] theorem {f.n}.rel_iff {ab} {r} [h : {one}] [g : {two}]
      [RightUnique R{k}] [LeftUnique R{k}] {inputs} {bindAll ys bs} {ips} :
      {source} ↔ {f.fiber "B" ys} :=
    ⟨{fw "A" bs rs right "h" xs ys},{fw "B" ds (inverses f.m) left "g" ys xs}⟩"
  f.judgmentRel

syntax (name := deriveIndexedRel) "#derive_indexed_rel " ident : command

elab_rules : command
  | `(#derive_indexed_rel $t:ident) => do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
    let f ← liftTermElabM <| inspectFamily n
    if f.judgment then return ← f.deriveJudgment
    f.declareData
    f.laws

end
end Transport.Indexed
