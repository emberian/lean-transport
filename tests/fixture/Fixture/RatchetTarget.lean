import Fixture.Spec

namespace Fixture.RatchetTarget
open Fixture.Spec

axiom unverifiedOracle : ∀ (P : Prop), P

/-- Axiom-free theorem in the baseline build (`axioms = []`). -/
theorem strict_pos_claim (bal amt : Nat) (h : checkTransfer bal amt = true) : amt > 0 := by
  simp [checkTransfer] at h
  omega

/-- Theorem whose surface statement mentions `boundedCheck x` (implicitly elaborating default `cap := 5`
into kernel `ConstantInfo.type`). When `cap`'s default silently drifts to `3`, `x ≤ 3 → x ≤ 5` is
provable by `omega`, yet the theorem's kernel `Expr` statement has silently mutated! -/
theorem bounded_five_claim (x : Nat) (h : boundedCheck x = true) : x ≤ 5 := by
  simp [boundedCheck] at h
  exact h.1

end Fixture.RatchetTarget
