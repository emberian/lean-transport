module
public import Transport.Parametricity
public meta import Lean

/-! # Deriving relational laws by simultaneous induction

The recursor determines the order of auxiliary motives for nested data.
Each motive states the very same law for the entire nested container.
This also works for fields such as a function returning a subtree.
-/

namespace Transport.BNF
open Parametricity
@[expose] public section
universe u v w z

-- Nested occurrences have to be syntactically positive in the kernel.
-- Use inductive presentations for products and arrays in that position.
inductive Pair {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    (R : Rel A B) (S : Rel C D) : A × C → B × D → Prop where
  | mk {a b c d} : R a b → S c d → Pair R S (a, c) (b, d)

inductive VectorRel {A : Type u} {B : Type v} (R : Rel A B) : Array A → Array B → Prop where
  | mk {a b} : ListRel R a b → VectorRel R ⟨a⟩ ⟨b⟩

theorem pair_eq {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    (R : Rel A B) (S : Rel C D) : Pair R S = ProdRel R S := by
  funext ⟨a,c⟩ ⟨b,d⟩
  exact propext ⟨fun | .mk h k => ⟨h,k⟩, fun h => .mk h.1 h.2⟩

theorem vector_eq {A : Type u} {B : Type v} (R : Rel A B) : VectorRel R = ArrayRel R := by
  funext ⟨a⟩ ⟨b⟩
  exact propext ⟨fun | .mk h => h, fun h => .mk h⟩

def exceptMap {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    (f : A → B) (g : C → D) : Except A C → Except B D
  | .ok x => .ok (g x)
  | .error e => .error (f e)

def arrayMap {A : Type u} {B : Type v} (f : A → B) (a : Array A) : Array B :=
  ⟨a.toList.map f⟩

theorem extRel {A : Type u} {B : Type v} {R S : Rel A B}
    (p : Rel.sub R S) (q : Rel.sub S R) : R = S :=
  funext fun x => funext fun y => propext ⟨p x y, q x y⟩

variable {A : Type u} {B : Type v} {C : Type w} {R : Rel A B} {S : Rel B C}

theorem splitEq {x y : A} (h : x = y) : Rel.comp Eq Eq x y := ⟨x,rfl,h⟩

theorem splitFn {I : Type z} {x : I → A} {z : I → C}
    (h : ∀ i, ∃ y, R (x i) y ∧ S y (z i)) :
    ∃ y : I → B, (∀ i, R (x i) (y i)) ∧ (∀ i, S (y i) (z i)) :=
  ⟨fun i => Classical.choose (h i), fun i => (Classical.choose_spec (h i)).1,
    fun i => (Classical.choose_spec (h i)).2⟩

theorem splitArr {I : Type z} {x : I → A} {z : I → C}
    (h : ∀ i, ∃ y, R (x i) y ∧ S y (z i)) :
    Rel.comp (Rel.arr (@Eq I) R) (Rel.arr Eq S) x z := by
  obtain ⟨y, p, q⟩ := splitFn h
  exact ⟨y, by rintro i _ rfl; exact p i, by rintro i _ rfl; exact q i⟩

theorem funRelEq {I : Type z} (R : Rel A B) :
    (fun (f : I → A) (g : I → B) => ∀ i, R (f i) (g i)) = Rel.arr Eq R := by
  funext f g
  exact propext ⟨fun h _ _ e => e ▸ h _, fun h i => h i i rfl⟩

theorem subOfTotal [h : LeftTotal R] : Rel.sub Eq (Rel.comp R R.inv) := by
  rintro x _ rfl
  obtain ⟨y,p⟩ := h.leftTotal x
  exact ⟨y,p,p⟩

theorem subOfUnique [h : LeftUnique R] : Rel.sub (Rel.comp R R.inv) Eq :=
  fun _ _ ⟨_,p,q⟩ => h.leftUnique p q

end

public meta section
open Lean Meta Elab Command

/-- Generated text only uses escaped declaration names, fresh local names
    and pretty-printed closed types. Each declaration goes through Lean's
    ordinary command elaborator (including termination and positivity). -/
def emit (src : String) : CommandElabM Unit := do
  let src := "open Transport.Parametricity Transport.BNF in\n" ++ src
  match Parser.runParserCategory (← getEnv) `command src with
  | .ok cmd => elabCommand cmd
  | .error e => throwError "could not parse derived declaration:\n{src}\n{e}"

def words (xs : Array String) := String.intercalate " " xs.toList
def vars (p : String) (k : Nat) := (Array.range k).map fun i => p ++ toString i
def app (f : String) (args : Array String) :=
  if args.isEmpty then f else "(" ++ f ++ " " ++ words args ++ ")"
def root (n : Name) := "_root_." ++ n.toString
def arrows (rs : Array String) (result : String) :=
  rs.foldr (fun r s => s!"(Rel.arr {r} {s})") result

inductive Shape where
  | param (idx : Nat)
  | fixed (ty : String)
  | fn (dom : String) (cod : Shape)
  | box (name : Name) (args : Array Shape)
  | self
  deriving Inhabited, BEq

partial def Shape.recursive : Shape → Bool
  | .self => true
  | .fn _ c => c.recursive
  | .box _ args => args.any (·.recursive)
  | _ => false

structure Ctor where
  name : Name
  fields : Array Shape
  deriving Inhabited

structure Family where
  shape : Shape
  ctors : Array Ctor
  deriving Inhabited

structure Plan where
  name : Name
  stem : Name
  k : Nat
  types : Array String
  families : Array Family
  builtin : Bool
  mapName : Name
  defining : Bool := false
  deriving Inhabited

private def closed (e : Expr) : MetaM String := do
  if e.hasFVar || e.hasLooseBVars then
    throwError "expected a fixed, nondependent type, got {e}"
  withOptions (fun o => pp.fullNames.set o true) do
    return "(" ++ (← ppExpr e).pretty 100000 ++ ")"

partial def shapeOf (n : Name) (ps : Array Expr) (e : Expr) : MetaM Shape := do
  if let some i := ps.idxOf? e then return .param i
  if e.isAppOf n && e.getAppArgs == ps then return .self
  if let .forallE _ d b _ := e then return .fn (← closed d) (← shapeOf n ps b)
  if let some head := e.getAppFn.constName? then
    if #[``List, ``Array, ``Prod, ``Sum, ``Option, ``Except].contains head then
      return .box head (← e.getAppArgs.mapM (shapeOf n ps))
  if e.getUsedConstants.contains n then throwError "unsupported recursive position {e}"
  return .fixed (← closed e)

def inspect (n : Name) (builtin := false) : MetaM Plan := do
  let info ← getConstInfoInduct n
  unless info.all == [n] && info.numIndices == 0 do
    throwError "expected a single, non-indexed datatype"
  forallTelescope info.type fun ps sort => do
    unless sort.isSort && !sort.isProp do throwError "expected a datatype in Type"
    let types ← ps.mapM fun p => do
      let d ← inferType p
      unless d.isSort && d.sortLevel!.isSucc do throwError "expected Type parameters"
      return if d.sortLevel! == .succ .zero then "Type" else "Type _"
    let us := info.levelParams.map Level.param
    let recName := mkRecName n
    let .recInfo recInfo ← getConstInfo recName | throwError "missing recursor for {n}"
    let recFn := mkAppN (mkConst recName (.zero :: us)) ps
    let motives ← inferArgumentTypesN recInfo.numMotives recFn
    let mut families := #[]
    for motive in motives do
      let d := motive.bindingDomain!
      let ty ← getConstInfoInduct d.getAppFn.constName!
      let mut ctors := #[]
      for c in ty.ctors do
        let ctor ← getConstInfoCtor c
        let ty ← inferType (mkAppN (mkConst c d.getAppFn.constLevels!) d.getAppArgs)
        let fields ← forallBoundedTelescope ty ctor.numFields fun xs _ =>
          xs.mapM fun x => do shapeOf n ps (← inferType x)
        ctors := ctors.push {name := c, fields}
      families := families.push {shape := ← shapeOf n ps d, ctors}
    let stem := if builtin then `Transport.BNF ++ n.appendAfter "Laws" else n
    let env ← getEnv
    let mapName := if builtin && n == ``Array then ``arrayMap
      else if builtin && n == ``Except then ``exceptMap
      else if !builtin && env.contains (n ++ `map) then n ++ `bnfMap else n ++ `map
    return { name := n, stem, k := ps.size, types, families, builtin, mapName }

def Plan.params (p : Plan) (groups : List String) : String := Id.run do
  let mut args := #[]
  for g in groups do
    for x in vars g p.k, t in p.types do args := args.push ("{" ++ x ++ " : " ++ t ++ "}")
  return words args

def Plan.bind (p : Plan) (r a b : String) (fn := false) (implicitArg := false) : String := Id.run do
  let mut args := #[]
  for x in vars r p.k, y in vars a p.k, z in vars b p.k do
    let ty := if fn then s!"{y} → {z}" else s!"Rel {y} {z}"
    let arg := x ++ " : " ++ ty
    args := args.push (if implicitArg then "{" ++ arg ++ "}" else "(" ++ arg ++ ")")
  return words args

partial def Plan.ty (p : Plan) (a : String) : Shape → String
  | .param i => a ++ toString i
  | .self => app (root p.name) (vars a p.k)
  | .fixed d => d
  | .fn d b => s!"({d} → {p.ty a b})"
  | .box n xs => app (root n) (xs.map (p.ty a))

def standardRel (n : Name) (nested : Bool) : String :=
  if nested && n == ``Array then root ``VectorRel
  else if nested && n == ``Prod then root ``Pair
  else root (`Transport.Parametricity ++ n.appendAfter "Rel")

def Plan.relName (p : Plan) :=
  if p.defining then "rel"
  else if p.builtin then standardRel p.name false else root (p.stem ++ `rel)

partial def Plan.rel (p : Plan) (rs : Array String) (s : Shape) (canonical := false) : String :=
  match s with
  | .param i => rs[i]!
  | .self => app p.relName rs
  | .fixed t => s!"(@Eq {t})"
  | .fn d c =>
    if c.recursive && !canonical then
      s!"(fun f g => ∀ i : {d}, {p.rel rs c} (f i) (g i))"
    else s!"(Rel.arr (@Eq {d}) {p.rel rs c canonical})"
  | .box n xs => app (standardRel n (s.recursive && !canonical)) (xs.map (p.rel rs · canonical))

def Plan.mapAt (p : Plan) (i : Nat) :=
  if i == 0 then p.mapName else p.mapName.appendAfter s!"Aux{i}"

partial def Plan.mapper (p : Plan) (fs : Array String) (s : Shape) : String :=
  match s with
  | .param i => fs[i]!
  | .fixed _ => "id"
  | .fn _ b => s!"(fun g i => {p.mapper fs b} (g i))"
  | _ =>
    if let some i := p.families.findIdx? (·.shape == s) then
      let name := p.mapAt i
      app (if p.defining then name.getString! else root name) fs
    else if let .box n xs := s then
      app (root (if n == ``Array then ``arrayMap else if n == ``Except then ``exceptMap else n ++ `map)) (xs.map (p.mapper fs))
    else "id"

def Plan.declare (p : Plan) : CommandElabM Unit := do
  let p := { p with defining := true }
  let ps := p.params ["A","B"]
  let rs := vars "R" p.k
  let mut ind := s!"@[parametric_rel] inductive {root p.stem}.rel {ps} {p.bind "R" "A" "B"} : {p.ty "A" .self} → {p.ty "B" .self} → Prop where"
  for c in p.families[0]!.ctors do
    let xs := vars "x" c.fields.size
    let ys := vars "y" c.fields.size
    let mut args := ""
    for x in xs, y in ys, f in c.fields do
      args := args ++ " {" ++ x ++ " : " ++ p.ty "A" f ++ "} {" ++ y ++ " : " ++ p.ty "B" f ++ "}"
    let mut ty := ""
    for x in xs, y in ys, f in c.fields do
      ty := ty ++ s!"{p.rel rs f} {x} {y} → "
    ind := ind ++ s!"\n  | {Name.mkSimple c.name.getString!}{args} : {ty}{p.rel rs .self} {app (root c.name) xs} {app (root c.name) ys}"
  emit ind
  let mut maps := "mutual"
  for family in p.families, i in [:p.families.size] do
    maps := maps ++ s!"\n  def {root (p.mapAt i)} {ps} {p.bind "f" "A" "B" true} : {p.ty "A" family.shape} → {p.ty "B" family.shape}"
    for c in family.ctors do
      let xs := vars "x" c.fields.size
      let args := c.fields.zipWith (fun t x => app (p.mapper (vars "f" p.k) t) #[x]) xs
      maps := maps ++ s!"\n    | {app (root c.name) xs} => {app (root c.name) args}"
  emit (maps ++ "\nend")

inductive Law where
  | mono | flip | join | split | same | diagonal | graph
  deriving BEq, Inhabited, Repr

def Law.name : Law → String
  | .mono => "rel_mono"
  | .flip => "rel_flip"
  | .join => "rel_join"
  | .split => "rel_split"
  | .same => "rel_same"
  | .diagonal => "rel_diagonal"
  | .graph => "map_related"

-- Container lemmas quantify over the resulting relation as well. For
-- Option (List α), for example, the premise is the entire List law.
def Law.container (l : Law) (p : Plan) : String :=
  let ab := p.params ["A","B"]
  let abc := p.params ["A","B","C"]
  let rs := p.bind "R" "A" "B"
  let ss := p.bind "S" "B" "C"
  let ts := p.bind "T" "A" "C"
  let hs := fun (f : Nat → String) => words <| (Array.range p.k).map fun i =>
    s!"(law{i} : {f i})"
  match l with
  | .flip => words #[ab, rs, p.bind "T" "B" "A",
      hs fun i => s!"∀ x y, R{i} x y → T{i} y x"]
  | .join => words #[abc, rs, ss, ts,
      hs fun i => s!"∀ x y, R{i} x y → ∀ z, S{i} y z → T{i} x z"]
  | .split => words #[abc, rs, ss, ts,
      hs fun i => s!"Rel.sub T{i} (Rel.comp R{i} S{i})"]
  | .graph => words #[ab, p.bind "f" "A" "B" true, p.bind "T" "A" "B",
      hs fun i => s!"∀ x, T{i} x (f{i} x)"]
  | .same => words #[p.params ["A"], p.bind "T" "A" "A",
      hs fun i => s!"Rel.sub T{i} Eq"]
  | .diagonal => words #[p.params ["A"], p.bind "T" "A" "A",
      hs fun i => s!"∀ x, T{i} x x"]
  | .mono => ""

def Law.binders (l : Law) (p : Plan) :=
  if p.builtin && l != .mono then l.container p else
  let ab := p.params ["A","B"]
  let rs := p.bind "R" "A" "B"
  match l with
  | .same | .diagonal => p.params ["A"]
  | .mono =>
    let hs := (Array.range p.k).map fun i => s!"(h{i} : Rel.sub R{i} S{i})"
    words #[ab, p.bind "R" "A" "B" false true, p.bind "S" "A" "B" false true, words hs]
  | .graph => ab ++ " " ++ p.bind "f" "A" "B" true
  | .flip => ab ++ " " ++ rs
  | .join | .split => words #[p.params ["A","B","C"], rs, p.bind "S" "B" "C"]

def equalities (k : Nat) := (vars "A" k).map fun a => s!"(@Eq {a})"
def inverses (k : Nat) := (vars "R" k).map fun r => s!"(Rel.inv {r})"
def composites (k : Nat) := (Array.range k).map fun i => s!"(Rel.comp R{i} S{i})"
def graphs (fs : Array String) := fs.map fun f => s!"(Rel.graph {f})"

def Law.goal (l : Law) (p : Plan) (s : Shape) (atX : Bool) : String :=
  let r := p.rel (vars "R" p.k) s
  let t := p.rel (vars "S" p.k) s
  let output := fun rs => p.rel (if p.builtin then vars "T" p.k else rs) s
  let eq := output (equalities p.k)
  let comp := output (composites p.k)
  let fs := vars "f" p.k
  let pre := if atX then "" else s!"∀ x : {p.ty "A" s}, "
  match l with
  | .mono => if !atX then s!"Rel.sub {r} {t}" else s!"∀ y, {r} x y → {t} x y"
  | .flip => pre ++ s!"∀ y, {r} x y → {output (inverses p.k)} y x"
  | .join => pre ++ s!"∀ y, {r} x y → ∀ z, {t} y z → {comp} x z"
  | .split => pre ++ s!"∀ z, {comp} x z → Rel.comp {r} {t} x z"
  | .same => pre ++ s!"∀ y, {eq} x y → x = y"
  | .diagonal => pre ++ s!"{eq} x x"
  | .graph => pre ++ s!"{output (graphs fs)} x ({p.mapper fs s} x)"

-- Pointwise versions of the same rules for constant-domain function spaces.
partial def Law.field (l : Law) (p : Plan) (s : Shape) (x h q ih : String) : String := Id.run do
  if let .fn _ b := s then
    let i := x.length
    let atI := fun v => if b.recursive then s!"({v} i{i})" else s!"({v} i{i} i{i} rfl)"
    let body := l.field p b s!"({x} i{i})" (atI h) (atI q) s!"({ih} i{i})"
    let intro := if b.recursive then s!"(fun i{i} => {body})"
      else s!"(by rintro i{i} _ rfl; exact {body})"
    match l with
    | .same => return s!"(funext fun i{i} => {body})"
    | .split =>
      let lem := if b.recursive then "splitFn" else "splitArr"
      return s!"({lem} (fun i{i} => {body}))"
    | _ => return intro
  let rest := match l with
    | .same | .mono | .flip | .split => #["_", h]
    | .join => #["_", h, "_", q]
    | _ => #[]
  if s.recursive then return app ih rest
  if let .box n xs := s then
    let lem := root (`Transport.BNF ++ n.appendAfter "Laws") ++ "." ++ l.name
    let vs := fun v => xs.map (p.rel (vars v p.k) ·)
    let fs := vars "f" p.k
    let out := fun rs => xs.map (p.rel (if p.builtin then vars "T" p.k else rs) ·)
    let args := match l with
      | .mono => #[]
      | .same | .diagonal => out (equalities p.k)
      | .flip => vs "R" ++ out (inverses p.k)
      | .join | .split => vs "R" ++ vs "S" ++ out (composites p.k)
      | .graph => xs.map (p.mapper fs) ++ out (graphs fs)
    let intro := match l with
      | .graph | .diagonal => "fun u => "
      | .join => "fun u _ v _ w => "
      | _ => "fun u _ v => "
    let rules := xs.map fun a => "(" ++ intro ++ l.field p a "u" "v" "w" "" ++ ")"
    return app lem (args ++ rules ++ #[x] ++ rest)
  if p.builtin && l != .mono then
    if let .param i := s then return app s!"law{i}" (#[x] ++ rest)
  match l with
  | .same => return h
  | .graph | .diagonal => return "rfl"
  | .mono => if let .param i := s then return s!"(h{i} _ _ {h})" else return h
  | .flip => if let .param _ := s then return h else return s!"(Eq.symm {h})"
  | .join =>
    if let .param _ := s then return s!"⟨_,{h},{q}⟩"
    else return s!"(Eq.trans {h} {q})"
  | .split =>
    if let .param _ := s then return h else return s!"(splitEq {h})"

private def Law.minor (l : Law) (p : Plan) (c : Ctor) : String := Id.run do
  let k := c.fields.size
  let xs := vars "x" k
  let hs := vars "p" k
  let qs := vars "q" k
  let ys := vars "w" k
  let mut inputs := xs
  let mut proofs := #[]
  for s in c.fields, i in [:k] do
    if s.recursive then inputs := inputs.push s!"ih{i}"
    proofs := proofs.push (l.field p s xs[i]! hs[i]! qs[i]! s!"ih{i}")
  -- The standard product and array relators reduce to a conjunction and
  -- a list relation. Their nested inductive counterparts use a constructor.
  let prod := p.builtin && p.name == ``Prod
  let arr := p.builtin && p.name == ``Array
  let tag := (Name.mkSimple c.name.getString!).toString
  let introRel := fun args => if prod then app "And.intro" args
    else if arr then args[0]! else app ("." ++ tag) args
  let mut steps := #[]
  if !inputs.isEmpty then steps := steps.push ("intro " ++ words inputs)
  if l != .diagonal && l != .graph then
    for j in [:(if l == .join then 2 else 1)] do
      let args := if j == 0 then hs else qs
      if prod || arr then
        steps := steps.push s!"rintro ⟨{if arr then "_" else "_,_"}⟩ witness{j}"
        if prod then steps := steps.push s!"obtain ⟨{args[0]!},{args[1]!}⟩ := witness{j}"
        else steps := steps.push s!"have {args[0]!} := witness{j}"
      else
        steps := steps.push s!"intro _ witness{j}"
        steps := steps.push s!"cases witness{j} with | {tag} {words args} => "
  let mut result := ""
  if l == .split then
    for pr in proofs, i in [:k] do
      steps := steps.push s!"obtain ⟨w{i},l{i},r{i}⟩ := {pr}"
    result := s!"⟨{app (root c.name) ys}, {introRel (vars "l" k)}, {introRel (vars "r" k)}⟩"
  else if l == .same then
    for pr in proofs do steps := steps.push s!"cases {pr}"
    result := "rfl"
  else result := introRel proofs
  -- Braces keep the continuation inside the one reachable constructor.
  let mut body := "exact " ++ result
  for step in steps.reverse do
    if step.endsWith "=> " then body := step ++ "{ " ++ body ++ " }"
    else body := step ++ "; " ++ body
  return "(by " ++ body ++ ")"

def Plan.laws (p : Plan) : CommandElabM Unit := do
  for l in #[Law.mono, .flip, .join, .split, .same, .diagonal, .graph] do
    let mut proof := s!"@{root (mkRecName p.name)} {words (vars "A" p.k)}"
    for f in p.families do
      proof := proof ++ s!"\n  (fun x => {l.goal p f.shape true})"
    for f in p.families do
      for c in f.ctors do proof := proof ++ "\n  " ++ l.minor p c
    emit s!"theorem {root p.stem}.{l.name} {l.binders p} : {l.goal p .self false} :=\n  {proof}"

end
end Transport.BNF
