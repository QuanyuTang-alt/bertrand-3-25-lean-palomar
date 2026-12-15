module

public import Bertrand325.EllipticProductHall
public import Bertrand325.WeierstrassAffineCompactification
public import Bertrand325.WeierstrassGraphCoordinates

@[expose] public noncomputable section

namespace Bertrand325

open OAI.NumberTheory.Transcendence
open IteratedPeriods
open scoped UpperHalfPlane

variable {κ : Type} [Fintype κ]
variable (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]

theorem ellipticProductBase_two_isUnit : IsUnit (2 : EllipticProductBase E κ) := by
  have h : IsUnit (2 : E) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_ofNat] using h.map (algebraMap E (EllipticProductBase E κ))

/-- Each factor gives its actual smooth affine elliptic family over the
common product base, with the pointed relative compactification. -/
def productWeierstrassCompactification (τ : κ → ℍ) (i : κ) :
    AffineCompactification (ellipticProductHall E τ).A :=
  weierstrassAffineCompactification (ellipticProductCoefficient E i 0)
    (ellipticProductCoefficient E i 1) (ellipticProductBase_two_isUnit E)
    (ellipticProductCoefficient_discriminant_isUnit i)

/-- The base coordinates include both the ordinary principal-open
coordinates and the manuscript's Weierstrass normalization. -/
def productWeierstrassGraphCoordinate :
    Option (κ × Fin 2) ⊕ (κ × Fin 3) → EllipticProductBase E κ :=
  Sum.elim (affinePolynomialOpenCoord (ellipticProductDiscriminant E κ))
    (fun ij => weierstrassGraphCoordinate (ellipticProductCoefficient E ij.1 0)
      (ellipticProductCoefficient E ij.1 1) (ellipticProductBase_two_isUnit E)
      (ellipticProductCoefficient_discriminant_isUnit ij.1) ij.2)

theorem productWeierstrassGraphCoordinate_adjoin :
    Algebra.adjoin E (Set.range (productWeierstrassGraphCoordinate (κ := κ) E)) = ⊤ := by
  apply top_unique
  rw [← affinePolynomialOpenCoord_adjoin (ellipticProductDiscriminant E κ)]
  apply Algebra.adjoin_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨.inl i, rfl⟩

end Bertrand325
