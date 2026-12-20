import Fixture.Model

namespace Fixture.TransferA
open Fixture.Model

theorem read_pos : ∀ b : Box, readBox b > 0 := fun _ => Nat.succ_pos _

end Fixture.TransferA
