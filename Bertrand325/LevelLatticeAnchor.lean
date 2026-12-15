module

public import Bertrand325.LevelWeierstrassFamily

@[expose] public noncomputable section

namespace Bertrand325

open scoped UpperHalfPlane

variable {κ : Type} [Fintype κ] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ)

/-- The chosen level point over the normalized lattice invariants. -/
def ellipticLevelLatticeAnchor : complexPolynomialOpen (ellipticLevelOpenPolynomial E κ) :=
  (exists_ellipticLevelLatticeAnchor E I hI τ).choose

end Bertrand325
