namespace Fixture.Spec

def checkTransfer (bal amt : Nat) : Bool :=
  amt ≤ bal && amt > 0

def boundedCheck (x : Nat) (cap : Nat := 5) : Bool :=
  x ≤ cap && x > 0

def unrelatedHelper (z : Nat) : Nat := z + 1

end Fixture.Spec
