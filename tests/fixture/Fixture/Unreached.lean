module

public section

namespace Fixture.Unreached

def fastDouble (n : Nat) : Nat := n + n
def slowDouble (n : Nat) : Nat := 2 * n

@[csimp] theorem slowDouble_eq_fastDouble : @slowDouble = @fastDouble := by
  funext n
  simp only [slowDouble, fastDouble]
  omega

def magicOffset : Nat := slowDouble 21

end Fixture.Unreached
end
