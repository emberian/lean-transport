namespace Fixture.Rep

abbrev Packet := Nat

def extent : Nat := 2

def pack (n : Nat) : Packet := n
def unpack (p : Packet) : Nat := p

theorem unpack_pack (n : Nat) : unpack (pack n) = n := rfl

def renderSlots : String :=
  String.intercalate "\n" ((List.range extent).map fun i => s!"def slot{i} : Nat := {i}")

@[irreducible] def CertWitness (m : Nat) : Prop :=
  ∃ r : Nat, r * r + 7 = m

theorem mkCertWitness (n : Nat) : CertWitness (n * n + 7) := by
  unfold CertWitness
  exact ⟨n, rfl⟩

end Fixture.Rep
