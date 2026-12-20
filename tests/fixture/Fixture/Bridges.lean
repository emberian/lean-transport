module
public import Transport.Parametricity
public import Fixture.Model

@[expose] public section

namespace Fixture.Bridges
open Transport.Parametricity Fixture.Model

def Matches : Rel Nat Box := fun n b => n = b.value

instance : RightTotal Matches := ⟨fun b => ⟨b.value, rfl⟩⟩

@[parametric] theorem read_bridge : Rel.arr Matches Eq score readBox := by
  intro n b h
  change n = b.value at h
  unfold score readBox
  omega

end Fixture.Bridges
