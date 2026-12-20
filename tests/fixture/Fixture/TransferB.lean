module
public import Fixture.Model

@[expose] public section

namespace Fixture.TransferB
open Fixture.Model

theorem read_pos : ∀ b : Box, readBox b > 0 := fun _ => Nat.succ_pos _

end Fixture.TransferB
