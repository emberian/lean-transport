module

@[expose] public section

namespace Fixture.Model

structure Box where
  value : Nat

def score (n : Nat) := n + 1
def readBox (b : Box) := b.value + 1
theorem positive (n : Nat) : score n > 0 := Nat.succ_pos _

end Fixture.Model
