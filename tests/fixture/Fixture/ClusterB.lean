import Fixture.ClusterBase

namespace Fixture.ClusterB
open Fixture.ClusterBase

theorem norm_id_gamma (z : Nat) (_h : z ≥ 0) : normalize z = z := by
  rfl

end Fixture.ClusterB
