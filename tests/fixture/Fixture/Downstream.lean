import Fixture.Unreached
import Fixture.Rep

namespace Fixture.Downstream
open Fixture.Rep

#guard Fixture.Unreached.magicOffset == 42

def send (n : Nat) : Packet := n
def receive (p : Packet) : Nat := p

#guard extent == 2

/-- info: 2 -/
#guard_msgs in
#eval extent

theorem extent_pin : extent = 2 := rfl

-- transport:gen Fixture.Rep.renderSlots
def slot0 : Nat := 0
def slot1 : Nat := 1
-- transport:end

#guard slot0 + slot1 == 1

/-- Multi-step proof whose existential witness `CertWitness` is `@[irreducible]`, so whole-body
`by simp`, `by omega`, `by rfl`, and `by grind` CANNOT prove the theorem; only surgical step
repair on the broken middle tactic preserves `have hw := mkCertWitness n` and closes it. -/
theorem certified_roundtrip :
    ∀ n : Nat, ∃ w : Nat, CertWitness w ∧ w = unpack (pack n) * unpack (pack n) + 7 := by
  intro n
  have hw : CertWitness (n * n + 7) := mkCertWitness n
  let target := n * n + 7
  have hrt : unpack (pack n) = n := by exact rfl
  refine ⟨target, hw, ?_⟩
  simp [target, hrt]

theorem roundtrip_cases : Nat → True
  | 0 => by
    have _h : unpack (pack 0) = 0 := by exact rfl
    trivial
  | k + 1 => by
    have _h : unpack (pack (k + 1)) = k + 1 := by exact rfl
    trivial

theorem roundtrip_where (n : Nat) : unpack (pack n) = n :=
  helper n
where
  helper (m : Nat) : unpack (pack m) = m := by
    exact rfl

class HasRoundtrip (α : Type) where
  check : ∀ n : Nat, unpack (pack n) = n

instance : HasRoundtrip Unit where
  check := by
    intro n
    exact rfl

end Fixture.Downstream
