import Fixture.ClusterBase

namespace Fixture.ClusterA
open Fixture.ClusterBase

theorem norm_id_alpha (a : Nat) : normalize a = a := by
  rfl

theorem norm_id_beta (item : Nat) : normalize item = item := by
  rfl

end Fixture.ClusterA
