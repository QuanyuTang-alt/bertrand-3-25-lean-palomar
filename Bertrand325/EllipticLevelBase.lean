module

public import Bertrand325.AffinePolynomialOpen
public import Bertrand325.EllipticLevelCoordinates
import Mathlib.Tactic

@[expose] public noncomputable section

open MvPolynomial
open scoped BigOperators TensorProduct

namespace Bertrand325

variable {E κ : Type} [Field E] [CharZero E] [Fintype κ]

/-- Per-factor equations inverted on the affine level-four chart. -/
def ellipticLevelOpenFactor (i : κ) : Fin 4 → MvPolynomial (κ × Fin 2) E :=
  ![X (i, 0), X (i, 1), 1 + X (i, 1) ^ 2, 1 - X (i, 1) ^ 2]

def ellipticLevelOpenPolynomial (E κ : Type) [Field E] [CharZero E] [Fintype κ] :
    MvPolynomial (κ × Fin 2) E :=
  ∏ j : κ × Fin 4, ellipticLevelOpenFactor j.1 j.2

abbrev EllipticLevelBase (E κ : Type) [Field E] [CharZero E] [Fintype κ] :=
  AffinePolynomialOpen (ellipticLevelOpenPolynomial E κ)

theorem ellipticLevelOpenPolynomial_aeval {F : Type} [Field F] [CharZero F] [Algebra E F]
    (x : κ × Fin 2 → F) (h : ∀ i, x (i, 0) ≠ 0 ∧ x (i, 1) ≠ 0 ∧
      1 + x (i, 1) ^ 2 ≠ 0 ∧ 1 - x (i, 1) ^ 2 ≠ 0) :
    aeval x (ellipticLevelOpenPolynomial E κ) ≠ 0 := by
  classical
  rw [ellipticLevelOpenPolynomial, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨i, j⟩ _
  rcases h i with ⟨h₁, h₂, h₃, h₄⟩
  fin_cases j <;> simp [ellipticLevelOpenFactor, h₁, h₂, h₃, h₄]

theorem ellipticLevelOpenPolynomial_ne_zero : ellipticLevelOpenPolynomial E κ ≠ 0 := by
  classical
  let x : κ × Fin 2 → E := fun j => (![1, 2] : Fin 2 → E) j.2
  have hx := ellipticLevelOpenPolynomial_aeval (E := E) x (by intro i; norm_num [x])
  exact fun h => hx (by rw [h, map_zero])

theorem ellipticLevelBase_smooth : Algebra.Smooth E (EllipticLevelBase E κ) :=
  affinePolynomialOpen_smooth _

theorem ellipticLevelBase_geometric (F : Type) [Field F] [Algebra E F] :
    IsDomain (EllipticLevelBase E κ ⊗[E] F) :=
  affinePolynomialOpen_geometric _ ellipticLevelOpenPolynomial_ne_zero F

theorem ellipticLevelBase_factor_isUnit (i : κ) (j : Fin 4) :
    IsUnit (algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
      (ellipticLevelOpenFactor i j)) := by
  classical
  let f : κ × Fin 4 → MvPolynomial (κ × Fin 2) E :=
    fun k => ellipticLevelOpenFactor k.1 k.2
  have h : f (i, j) ∣ ∏ k, f k := Finset.dvd_prod_of_mem f (Finset.mem_univ (i, j))
  have h' : ellipticLevelOpenFactor (E := E) i j ∣ ellipticLevelOpenPolynomial E κ := h
  exact IsLocalization.Away.isUnit_of_dvd (S := EllipticLevelBase E κ) _ h'

omit [Fintype κ] in
/-- The square-root labels are regular polynomials in the two level parameters. -/
def ellipticLevelSqrtPolynomial (I : E) (i : κ) : Fin 3 → MvPolynomial (κ × Fin 2) E :=
  let u := X (i, 0)
  let t := X (i, 1)
  ![C ((2 : E)⁻¹) * u * (1 + t ^ 2), u * t, C ((2 * I)⁻¹) * u * (1 - t ^ 2)]

omit [Fintype κ] in
theorem ellipticLevelSqrtPolynomial_relation (I : E) (hI : I ^ 2 = -1) (i : κ) :
    ellipticLevelSqrtPolynomial I i 1 ^ 2 =
      ellipticLevelSqrtPolynomial I i 0 ^ 2 + ellipticLevelSqrtPolynomial I i 2 ^ 2 := by
  have hconst : ((2 * I)⁻¹ : E) ^ 2 = -((2 : E)⁻¹ ^ 2) := by
    rw [inv_pow, inv_pow, mul_pow, hI, mul_neg, mul_one, neg_inv]
  have hconst₂ : ((2 : E)⁻¹ ^ 2) = (4 : E)⁻¹ := by norm_num
  let u : MvPolynomial (κ × Fin 2) E := X (i, 0)
  let t : MvPolynomial (κ × Fin 2) E := X (i, 1)
  change (u * t) ^ 2 =
    (C ((2 : E)⁻¹) * u * (1 + t ^ 2)) ^ 2 + (C ((2 * I)⁻¹) * u * (1 - t ^ 2)) ^ 2
  simp only [mul_pow, ← map_pow, hconst, hconst₂, map_neg]
  have he : (4 : MvPolynomial (κ × Fin 2) E) * C ((4 : E)⁻¹) = 1 := by
    rw [← map_ofNat C 4, ← map_mul]
    norm_num
  linear_combination
    -(u ^ 2 * t ^ 2) * he

/-- Every labelled square root is a unit on the affine level chart. -/
theorem ellipticLevelSqrt_isUnit (I : E) (hI : I ^ 2 = -1) (i : κ) (j : Fin 3) :
    IsUnit (algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
      (ellipticLevelSqrtPolynomial I i j)) := by
  have hni : I ≠ 0 := by
    intro hz
    norm_num [hz] at hI
  let e := algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
  have h₀ : IsUnit (e (X (i, 0))) := ellipticLevelBase_factor_isUnit (E := E) i 0
  have h₁ : IsUnit (e (X (i, 1))) := ellipticLevelBase_factor_isUnit (E := E) i 1
  have h₂ : IsUnit (e (1 + X (i, 1) ^ 2)) := ellipticLevelBase_factor_isUnit (E := E) i 2
  have h₃ : IsUnit (e (1 - X (i, 1) ^ 2)) := ellipticLevelBase_factor_isUnit (E := E) i 3
  have hu₁ : IsUnit (e (C ((2 : E)⁻¹))) :=
    ((isUnit_iff_ne_zero.mpr (by norm_num : (2 : E)⁻¹ ≠ 0)).map C).map e
  have hu₂ : IsUnit (e (C ((2 * I)⁻¹))) :=
    ((isUnit_iff_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) hni))).map C).map e
  change IsUnit (e (ellipticLevelSqrtPolynomial I i j))
  fin_cases j
  · change IsUnit (e (C ((2 : E)⁻¹) * X (i, 0) * (1 + X (i, 1) ^ 2)))
    rw [map_mul, map_mul]
    exact (hu₁.mul h₀).mul h₂
  · change IsUnit (e (X (i, 0) * X (i, 1)))
    rw [map_mul]
    exact h₀.mul h₁
  · change IsUnit (e (C ((2 * I)⁻¹) * X (i, 0) * (1 - X (i, 1) ^ 2)))
    rw [map_mul, map_mul]
    exact (hu₂.mul h₀).mul h₃

end Bertrand325
