module

public import Bertrand325.EllipticProductBase
public import Bertrand325.PolynomialOpenHall

@[expose] public noncomputable section

namespace Bertrand325

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open scoped UpperHalfPlane

variable {κ : Type} [Fintype κ]

/-- The actual product of the Weierstrass parameter bases, anchored at the
tuple of the marked lattice cubics. -/
def ellipticProductHall (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] (τ : κ → ℍ) : Hall :=
  polynomialOpenHall E (ellipticProductDiscriminant E κ)
    ellipticProductDiscriminant_ne_zero (ellipticProductAnchor τ)

theorem ellipticProductHall_loc (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] (τ : κ → ℍ) :
    let H := ellipticProductHall E τ
    IsCoveringMap H.loc ∧ Function.Surjective H.loc ∧ SimplyConnectedSpace H.Mark :=
  polynomialOpenHall_loc_properties E (ellipticProductDiscriminant E κ)
    ellipticProductDiscriminant_ne_zero (ellipticProductAnchor τ)

end Bertrand325
