module

public import Bertrand325.EllipticBettiOrder

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {H : Hall} {X : Cell (SchFT H.A)} {i : ℤ}

/-- Changing the order of the geometric marking preserves its integral
Betti lattice. -/
theorem swapEllipticMarking_integral (m : Marking H (Fin 2) X i) (p : H.Mark)
    (hI : X.IntegralBasis (H.seat (H.loc p)) i (m.b p)) :
    X.IntegralBasis (H.seat (H.loc p)) i ((swapEllipticMarking m).b p) := by
  have e : Set.range ((swapEllipticMarking m).b p) = Set.range (m.b p) := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨ellipticBettiSwap j,(swapEllipticMarking_apply m p j).symm⟩
    · rintro ⟨j,rfl⟩
      refine ⟨ellipticBettiSwap.symm j, ?_⟩
      rw [swapEllipticMarking_apply,Equiv.apply_symm_apply]
  change Submodule.span ℤ (Set.range ((swapEllipticMarking m).b p)) = _
  rw [e]
  exact hI

end Bertrand325
