import Fixture.Spec

namespace Fixture.SpecProofs
open Fixture.Spec

/-- Soundness theorem relying on the `&& amt > 0` guard (refuted when the guard is dropped). -/
theorem checkTransfer_pos (bal amt : Nat) (h : checkTransfer bal amt = true) : amt > 0 := by
  simp [checkTransfer] at h
  omega

/-- Incomplete spec theorem (planted `typeSurvivor`): mentions `checkTransfer` in its statement
but ignores the `&& amt > 0` guard, compiling green even when the guard is deleted! -/
theorem checkTransfer_le_only (bal amt : Nat) (h : checkTransfer bal amt = true) : amt ≤ bal := by
  simp [checkTransfer] at h
  omega

/-- Orthogonal theorem outside `Cone(checkTransfer)`. -/
theorem unrelatedHelper_pos (z : Nat) : unrelatedHelper z > 0 := by
  simp [unrelatedHelper]

end Fixture.SpecProofs
