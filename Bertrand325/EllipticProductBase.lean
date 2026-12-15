module

public import Bertrand325.AffinePolynomialOpenTopology
public import Bertrand325.EllipticFamily
public import Bertrand325.EllipticFiber
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial
open scoped BigOperators UpperHalfPlane

variable {E κ : Type} [Field E] [CharZero E] [Fintype κ]

/-- The product Weierstrass base, with the discriminant of every factor
inverted. Its coordinates are the coefficients of the short monic equations. -/
def ellipticProductDiscriminant (E κ : Type) [Field E] [CharZero E] [Fintype κ] :
    MvPolynomial (κ × Fin 2) E :=
  ∏ i : κ, rename (fun j => (i, j)) (ellipticParameterDiscriminant E)

abbrev EllipticProductBase (E κ : Type) [Field E] [CharZero E] [Fintype κ] :=
  AffinePolynomialOpen (ellipticProductDiscriminant E κ)

theorem ellipticProductDiscriminant_aeval {F : Type} [CommRing F] [Algebra E F]
    (x : κ × Fin 2 → F) :
    aeval x (ellipticProductDiscriminant E κ) = ∏ i : κ,
      (4 * x (i, 0) ^ 3 + 27 * x (i, 1) ^ 2) := by
  classical
  simp [ellipticProductDiscriminant, ellipticParameterDiscriminant, aeval_rename]

theorem ellipticProductDiscriminant_ne_zero : ellipticProductDiscriminant E κ ≠ 0 := by
  classical
  let x : κ × Fin 2 → E := fun i => (![1, 0] : Fin 2 → E) i.2
  have h : aeval x (ellipticProductDiscriminant E κ) ≠ 0 := by
    rw [ellipticProductDiscriminant_aeval]
    simp [x]
  exact fun hz => h (by rw [hz, map_zero])

def ellipticProductCoefficient (E : Type) [Field E] [CharZero E] (i : κ) (j : Fin 2) :
    EllipticProductBase E κ :=
  affinePolynomialOpenCoord (ellipticProductDiscriminant E κ) (some (i, j))

theorem ellipticProductCoefficient_discriminant_isUnit (i : κ) :
    IsUnit (4 * ellipticProductCoefficient E i 0 ^ 3 + 27 * ellipticProductCoefficient E i 1 ^ 2) := by
  classical
  let d (i : κ) := rename (fun j => (i, j)) (ellipticParameterDiscriminant E)
  have h := IsLocalization.Away.isUnit_of_dvd (S := EllipticProductBase E κ)
    (ellipticProductDiscriminant E κ) (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  simpa only [d, ellipticParameterDiscriminant, map_add, map_mul, map_pow,
    map_ofNat, rename_X, ellipticProductCoefficient, affinePolynomialOpenCoord] using h

/-- The center chosen in the product base is the actual tuple of lattice
cubics. -/
def ellipticProductAnchor [Algebra E ℂ] (τ : κ → ℍ) :
    complexPolynomialOpen (ellipticProductDiscriminant E κ) := by
  let x : κ × Fin 2 → ℂ := fun ij =>
    (![(periodCubic (nomePeriodPair (τ ij.1))).a₄,
      (periodCubic (nomePeriodPair (τ ij.1))).a₆] : Fin 2 → ℂ) ij.2
  refine ⟨x, ?_⟩
  change aeval x (ellipticProductDiscriminant E κ) ≠ 0
  rw [ellipticProductDiscriminant_aeval]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have h := nomePeriodCubic_discriminant_ne_zero (τ i)
  rw [periodCubic_discriminant] at h
  have he : 4 * x (i, 0) ^ 3 + 27 * x (i, 1) ^ 2 =
      -((nomePeriodPair (τ i)).g₂ ^ 3 - 27 * (nomePeriodPair (τ i)).g₃ ^ 2) / 16 := by
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, periodCubic]
    ring
  rw [he]
  exact div_ne_zero (neg_ne_zero.mpr h) (by norm_num)

end Bertrand325
