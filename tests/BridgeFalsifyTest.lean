import Transport.BridgeFalsify

open Lean Meta Elab Transport.BridgeFalsify

namespace TestBridge

-- Test verdicts independently of scheduling delays on busy builders.
-- The worker keeps its interactive deadline and the same reduction limits.
private def testBudgetMs : Nat := 2000

elab "#screen " expected:ident witness:(str)? " => " p:term : command =>
  Command.liftTermElabM do
    let e ← Term.elabType p
    Term.synthesizeSyntheticMVarsNoPostponing
    let prop ← instantiateMVars e
    let r ← screenBridge prop (budgetMs := testBudgetMs)
    let actual := (toJson r.verdict).getStr?.toOption
    unless actual == some expected.getId.toString do
      throwError "unexpected verdict on {prop}\n{repr r}"
    match r.verdict with
    | .falsified =>
      unless r.refutationChecked && r.counterexample.isSome && r.testedWitnesses > 0 do
        throwError "missing kernel refutation or witness: {repr r}"
      if let some w := witness then
        unless (r.counterexample.getD "").contains w.getString do
          throwError "expected {w}, got {repr r}"
    | .plausible =>
      unless r.testedWitnesses > 0 && r.counterexample.isNone && !r.refutationChecked do
        throwError "bad sample count or spurious counterexample: {repr r}"
    | _ =>
      unless r.testedWitnesses == 0 && r.counterexample.isNone && !r.refutationChecked do
        throwError "inconclusive sample was counted: {repr r}"

structure Header where
  tag : Nat
  ok : Bool

structure Container where
  header : Header
  data : List Nat

inductive Tree where
  | leaf
  | node (x : Nat) (l r : Tree)
  deriving DecidableEq

opaque predicate : Nat → Prop := fun n => n = 42

@[irreducible] def shift (n : Nat) := n + 1

#screen plausible => ∀ n : Nat, shift n = 1 + n
#screen falsified "n := 0" => ∀ n : Nat, shift n = n
#screen plausible => ∀ n : Nat, n < 3 → n + 1 ≤ 3
#screen falsified "n := 124" => ∀ n : Nat, n > 123 → n < 125 → n = 0
#screen falsified => ∀ x y : Nat, y = x + 101 → x = y
#screen falsified => ∀ n : Int, n < 0 → n ≥ 1
#screen falsified => ∀ b : Bool, b = true
#screen falsified => ∀ n : UInt8, n + 1 > n
#screen falsified => ∀ n : UInt16, n > 0
#screen falsified => ∀ n : UInt32, n > 0
#screen falsified => ∀ n : UInt64, n > 0
#screen falsified => ∀ n : USize, n > 0
#screen falsified => ∀ n : BitVec 32, n > 0
#screen falsified "xs := [0, 0]" => ∀ xs : List Nat, xs.eraseDups.length = xs.length
#screen falsified "195" => ∀ xs : List Nat, 195 ∈ xs → xs.length = 0
#screen falsified "137" => ∀ x : Nat, x ∈ #[42, 137] → x = 42
#screen falsified => ∀ xs : Array Nat, xs.size = 12 → xs.size < 10
#screen falsified => ∀ s : String, s.length = 0
#screen falsified => ∀ p : Nat × Bool, p.1 = 162 → p.2 = true
#screen falsified => ∀ t : Tree, t = .leaf
#screen falsified "319" => ∀ n : Nat, some n = some 319 → n < 300
#screen falsified => ∀ o : Option Nat, o = some 312 → o.isNone
#screen falsified => ∀ s : Sum Bool Nat, s.isLeft
#screen falsified => ∀ e : Except String Bool, e.toOption.isSome
#screen falsified "829" => ∀ p : Container, p.header.tag = 829 → p.header.ok = false
#screen falsified "(closed goal)" => 4 + 1 = 4
#screen vacuous_sample => ∀ x : Nat, x < 0 → x = 1
#screen vacuous_sample => ∀ x : Nat, x > 2 → x < 1 → x = 42
#screen non_executable => ∀ (α : Type) (x : α), x = x
#screen non_executable => ∀ x : Nat, predicate x
#screen non_executable => ∀ x : Nat, predicate x → x = 0

run_meta do
  let closed ← mkEq (mkNatLit 1) (mkNatLit 2)
  let expired ← screenBridge closed (budgetMs := 0)
  unless expired.verdict == .non_executable && expired.testedWitnesses == 0 &&
      expired.reason == some "sampling budget exhausted" do
    throwError "ignored expired deadline: {repr expired}"

-- Close a real goal with a let dependency, dead data and a proof assumption.
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `n nat fun n =>
    withLocalDeclD `junk nat fun _ => do
      withLetDecl `k nat (← mkAdd n (mkNatLit 1)) fun k => do
        let h ← mkEq k (mkNatLit 2)
        withLocalDeclD `h h fun _ => do
          let g ← mkFreshExprMVar (← mkEq n (mkNatLit 1))
          let prop ← closeGoal g.mvarId!
          if prop.hasFVar || prop.hasMVar || prop.getForallArity != 2 then
            throwError "unexpected closure: {prop}"
          let r ← screenBridge prop (budgetMs := testBudgetMs)
          unless r.verdict == .plausible && r.testedWitnesses == 1 do throwError "dropped a hypothesis: {repr r}"

end TestBridge
