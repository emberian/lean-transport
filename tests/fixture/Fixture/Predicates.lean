namespace Fixture.Predicates

def helperGuard (n : Nat) : Prop := n > 0 ∧ n ≤ 5
def Spec (n : Nat) : Prop := helperGuard n ∧ n ≤ 10
def Wrapped (n : Nat) : Prop := Spec n
def Reject (p : Prop) : Prop := ¬p
def Forbidden (n : Nat) : Prop := Reject (Wrapped n)

end Fixture.Predicates
