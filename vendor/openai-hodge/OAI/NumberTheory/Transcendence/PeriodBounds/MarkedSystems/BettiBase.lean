module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import OAI.NumberTheory.Transcendence.Geo.An.Basic

/-! The geometric evaluation from upstream `MarkedSystems.ArithmeticSystem`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open AlgebraicGeometry

namespace Hall
variable (H : Hall)

def seat : C(H.Pt, (Sp H.A).pt ℂ) :=
  ⟨fun x => Sp.pt x.toRingHom, Sp.continuous_pt fun _ => Sol.continuous_apply _⟩

end Hall
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
