import Transport

open Transport Transport.Parametricity

namespace TransportTests

theorem arithmetic (n : Nat) (P : Nat → Prop) (h : P (n + 1)) : P (1 + n) := by
  eexact h

theorem word (x : BitVec 32) (P : BitVec 32 → Prop) (h : P (x + 3)) : P (3 + x) := by
  eassumption

theorem list (xs : List Nat) (P : List Nat → Prop) (h : P xs) : P (xs ++ []) := by
  eexact h

theorem step {P : Nat → Prop} (n : Nat) (h : P n) : P n ∧ 1 + n = n + 1 :=
  ⟨h, Nat.add_comm ..⟩

theorem applyStep (n : Nat) (P : Nat → Prop) (h : P n) : P n ∧ n + 1 = n + 1 := by
  eapply step
  exact h

theorem relation {A : Type} (R : Rel A A) (P : Rel A A → Prop) (h : P R) :
    P (Rel.comp R Eq) := by
  eexact h

theorem relator (P : Rel (List Nat) (List Nat) → Prop) (h : P Eq) : P (ListRel Eq) := by
  eassumption

def mirror (x : Nat) := 1 + x
@[eunif_hint] theorem mirror_hint (x : Nat) : mirror x = x + 1 := Nat.add_comm 1 x

theorem custom (P : Nat → Prop) (x : Nat) (h : P (x + 1)) : P (mirror x) := by
  eexact h

def shell (n : Nat) := n
@[eunif_hint local_rec] theorem shell_hint (n : Nat) : shell n = n := rfl

theorem recursiveHint (P : Nat → Prop) (n : Nat) (h : P (n + 1)) :
    P (shell (mirror n)) := by eexact h

#simps_to (([1, 2] : List Nat) ++ [])

theorem normal (xs : List Nat) : xs ++ [] = xs := by
  have_simps_to h : xs ++ []
  exact h

open Lean Meta in
run_meta do
  let nat := mkConst ``Nat
  let x ← mkFreshExprMVar nat
  let plus (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
  let a := mkNatLit 1
  let b := mkNatLit 2
  let l ← mkAppM ``Prod.mk #[x, a]
  let r ← eUnify l (← mkAppM ``Prod.mk #[b, b]) { simp := false, arith := false }
  if r.isSome || (← x.mvarId!.isAssigned) then
    throwError "failure leaked a binding {r} {← instantiateMVars x}"
  let f ← mkFreshExprMVar (← mkArrow nat nat)
  let lhs := mkApp f (plus a b)
  let rhs := mkApp (mkConst ``Nat.succ) (mkApp (mkConst ``Nat.succ) (plus a b))
  let cfg : EUnifCfg := { simp := false, arith := false }
  if (← eUnify lhs rhs { cfg with maxHouDepth := 0 }).isSome then
    throwError "example no longer distinguishes pattern unification"
  let some p ← eUnify lhs rhs cfg | throwError "imitation failed"
  check p
  logInfo m!"synthesized {← instantiateMVars f}"
  unless ← isDefEq (mkApp f b) (mkApp (mkConst ``Nat.succ) (mkApp (mkConst ``Nat.succ) b)) do
    throwError "expected imitation followed by projection"

inductive Reach (x : Nat) : Prop where
  | start : Reach x

inductive Finish (x : Nat) : Prop where
  | done : Reach x → Finish x

inductive Blocked : Prop

section
attribute [local zip_safe] And.intro
attribute [local zip_rule 70] Finish.done
attribute [local zip_rule 30] Reach.start

@[local zip_rule 800] theorem deadEnd (x : Nat) (_ : Blocked) : Finish x :=
  .done .start

theorem search (n : Nat) : Finish n ∧ Reach n := by zip?

theorem partialSearch (n : Nat) (p q : Prop) (h : p) : Finish n ∧ (p ∨ q) := by
  zip
  guard_target = p ∨ q
  exact Or.inl h
end

theorem arrayPush : ∀ xs : Array Nat, (xs.push 7).size = xs.size + 1 := by
  transfer?
  guard_target = ∀ xs : List Nat, (xs ++ [7]).length = xs.length + 1
  simp

theorem bytePush (xs : ByteArray) : (xs.push 7).size = xs.size + 1 := by
  transfer
  simp

structure Counter where
  count : Nat
  pad : Bool

def CountRel : Rel Nat Counter := fun n c => n = c.count

instance : RightTotal CountRel := ⟨fun c => ⟨c.count, rfl⟩⟩
instance : LeftTotal CountRel := ⟨fun n => ⟨⟨n, false⟩, rfl⟩⟩

@[parametric] theorem read : Rel.arr CountRel Eq id Counter.count := fun _ _ h => h

theorem count : ∀ c : Counter, c.count ≤ c.count + 2 := by
  transfer? [CountRel]
  guard_target = ∀ n : Nat, id n ≤ id n + 2
  omega

theorem witness : ∃ c : Counter, c.count = 5 := by
  transfer [CountRel]
  exact ⟨5, rfl⟩

def Good (c : Counter) : Prop := c.pad = true
def Checked : Rel Nat Counter := fun n c => n = c.count ∧ Good c

@[zip_rule 20] theorem valid : DomainRightTotal Checked Good :=
  ⟨fun c h => ⟨c.count, rfl, h⟩⟩

example : DomainRightTotal Checked Good := by eliminate_domrng

@[parametric] theorem checkedRead : Rel.arr Checked Eq id Counter.count := fun _ _ h => h.1

theorem guarded : ∀ c : Counter, Good c → c.count < c.count + 1 := by
  transfer? [Checked]
  guard_target = ∀ n : Nat, id n < id n + 1
  omega

section
attribute [local zip_safe] deadEnd
attribute [local zip_rule 1000] Finish.done Reach.start

inductive Wrapped : Prop where
  | mk (h : Blocked)

theorem committed (n : Nat) (h : Wrapped) : Finish n := by
  zip
  guard_target = Blocked
  exact h.casesOn id
end

theorem nested : ∀ xs : List Counter, (xs.map Counter.count).length = xs.length := by
  transfer [CountRel]
  guard_target = ∀ ns : List Nat, (ns.map id).length = ns.length
  simp

theorem rejectMissingGrade : ∀ c : Counter, c.count = c.count := by
  fail_if_success transfer [Checked]
  intro
  rfl

theorem rejectIdentity : ∀ n : Nat, n = n := by
  fail_if_success transfer
  intro
  rfl

#print axioms arithmetic
#print axioms word
#print axioms relation
#print axioms search
#print axioms arrayPush
#print axioms guarded

open Lean Meta in
#eval show MetaM Unit from do
  let targets := #[``arithmetic, ``word, ``list, ``applyStep, ``relation, ``relator,
    ``custom, ``recursiveHint, ``normal, ``search, ``partialSearch, ``committed,
    ``arrayPush, ``bytePush, ``count, ``witness, ``guarded, ``nested]
  for n in targets do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"
  IO.println s!"[OK] Transfer and search axioms checked for {targets.size} declarations"

end TransportTests
