import Fixture.Predicates

namespace Fixture.PredicateProofs
open Fixture.Predicates

theorem foo_sound (n : Nat) : Wrapped n → n ≤ 10 := fun h => h.2
theorem foo_one : Wrapped 1 := by simp [Wrapped, Spec, helperGuard]
theorem double_flip : Forbidden 1 → False := fun h => h foo_one
theorem both (n : Nat) : Wrapped n ↔ Wrapped n := Iff.rfl
theorem proof_only : True := by
  have _h : Wrapped 1 := by simp [Wrapped, Spec, helperGuard]
  trivial
theorem unrelated : True := trivial
theorem via_name : True := trivial

end Fixture.PredicateProofs
