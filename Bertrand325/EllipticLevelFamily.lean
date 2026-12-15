module

public import Bertrand325.EllipticLevelBase
public import Bertrand325.EllipticProductBase
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial

variable {E κ : Type} [Field E] [CharZero E] [Fintype κ]

/-- The ordered two-torsion roots on the affine level chart, reconstructed
from the squared differences and the zero sum of the roots. -/
def ellipticLevelTwoTorsion (I : E) (i : κ) : Fin 3 → EllipticLevelBase E κ :=
  let e := algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
  let y := e (ellipticLevelSqrtPolynomial I i 1)
  let z := e (ellipticLevelSqrtPolynomial I i 2)
  let w := algebraMap E (EllipticLevelBase E κ) (-(3 : E)⁻¹) * (y ^ 2 + z ^ 2)
  ![w + y ^ 2, w + z ^ 2, w]

theorem ellipticLevelTwoTorsion_sum (I : E) (i : κ) :
    ellipticLevelTwoTorsion I i 0 + ellipticLevelTwoTorsion I i 1 +
      ellipticLevelTwoTorsion I i 2 = 0 := by
  let A := EllipticLevelBase E κ
  let e := algebraMap (MvPolynomial (κ × Fin 2) E) A
  let y := e (ellipticLevelSqrtPolynomial I i 1)
  let z := e (ellipticLevelSqrtPolynomial I i 2)
  let c := algebraMap E A (-(3 : E)⁻¹)
  have hc : 3 * c = -1 := by
    change (3 : A) * algebraMap E A (-(3 : E)⁻¹) = -1
    rw [← map_ofNat (algebraMap E A) 3, ← map_mul, show (3 : E) * -(3 : E)⁻¹ = -1 by norm_num]
    simp
  change c * (y ^ 2 + z ^ 2) + y ^ 2 + (c * (y ^ 2 + z ^ 2) + z ^ 2) +
    c * (y ^ 2 + z ^ 2) = 0
  linear_combination (y ^ 2 + z ^ 2) * hc

theorem ellipticLevelTwoTorsion_differences (I : E) (hI : I ^ 2 = -1) (i : κ) :
    let e := algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
    let t := ellipticLevelTwoTorsion I i
    t 0 - t 1 = (e (ellipticLevelSqrtPolynomial I i 0)) ^ 2 ∧
      t 0 - t 2 = (e (ellipticLevelSqrtPolynomial I i 1)) ^ 2 ∧
      t 1 - t 2 = (e (ellipticLevelSqrtPolynomial I i 2)) ^ 2 := by
  let e := algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
  let x := e (ellipticLevelSqrtPolynomial I i 0)
  let y := e (ellipticLevelSqrtPolynomial I i 1)
  let z := e (ellipticLevelSqrtPolynomial I i 2)
  let w := algebraMap E (EllipticLevelBase E κ) (-(3 : E)⁻¹) * (y ^ 2 + z ^ 2)
  have h : y ^ 2 = x ^ 2 + z ^ 2 := by
    simpa only [map_add, map_pow] using congrArg e (ellipticLevelSqrtPolynomial_relation I hI i)
  change (w + y ^ 2) - (w + z ^ 2) = x ^ 2 ∧
    (w + y ^ 2) - w = y ^ 2 ∧ (w + z ^ 2) - w = z ^ 2
  exact ⟨by linear_combination h, by ring, by ring⟩

/-- Coefficients of the short Weierstrass equation on the level chart. -/
def ellipticLevelCoefficient (I : E) (i : κ) : Fin 2 → EllipticLevelBase E κ :=
  let u := ellipticLevelTwoTorsion I i 0
  let v := ellipticLevelTwoTorsion I i 1
  let w := ellipticLevelTwoTorsion I i 2
  ![u * v + u * w + v * w, -(u * v * w)]

theorem ellipticLevelCoefficient_discriminant_isUnit (I : E) (hI : I ^ 2 = -1) (i : κ) :
    IsUnit (4 * ellipticLevelCoefficient I i 0 ^ 3 + 27 * ellipticLevelCoefficient I i 1 ^ 2) := by
  let u := ellipticLevelTwoTorsion I i 0
  let v := ellipticLevelTwoTorsion I i 1
  let w := ellipticLevelTwoTorsion I i 2
  let t := (u - v) * (u - w) * (v - w)
  have hw : w = -(u + v) := by
    have h := ellipticLevelTwoTorsion_sum I i
    change u + v + w = 0 at h
    linear_combination h
  obtain ⟨h₁, h₂, h₃⟩ := ellipticLevelTwoTorsion_differences I hI i
  have ht : IsUnit t := by
    change IsUnit ((u - v) * (u - w) * (v - w))
    rw [h₁, h₂, h₃]
    exact (((ellipticLevelSqrt_isUnit I hI i 0).pow 2).mul
      ((ellipticLevelSqrt_isUnit I hI i 1).pow 2)).mul ((ellipticLevelSqrt_isUnit I hI i 2).pow 2)
  have hΔ : 4 * ellipticLevelCoefficient I i 0 ^ 3 +
      27 * ellipticLevelCoefficient I i 1 ^ 2 = -t ^ 2 := by
    change 4 * (u * v + u * w + v * w) ^ 3 + 27 * (-(u * v * w)) ^ 2 =
      -((u - v) * (u - w) * (v - w)) ^ 2
    rw [hw]
    ring
  rw [hΔ]
  exact (ht.pow 2).neg

theorem ellipticLevelDiscriminant_eval_isUnit (I : E) (hI : I ^ 2 = -1) :
    IsUnit (aeval (fun ij : κ × Fin 2 => ellipticLevelCoefficient I ij.1 ij.2)
      (ellipticProductDiscriminant E κ)) := by
  classical
  rw [ellipticProductDiscriminant_aeval]
  let d (i : κ) :=
    4 * ellipticLevelCoefficient I i 0 ^ 3 + 27 * ellipticLevelCoefficient I i 1 ^ 2
  let units (i : κ) : (EllipticLevelBase E κ)ˣ :=
    (ellipticLevelCoefficient_discriminant_isUnit I hI i).unit
  refine ⟨∏ i : κ, units i, ?_⟩
  change (Units.coeHom (EllipticLevelBase E κ)) (∏ i : κ, units i) = ∏ i : κ, d i
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact (ellipticLevelCoefficient_discriminant_isUnit I hI i).unit_spec

/-- The level parameter chart maps to the original product Weierstrass
base by the actual short-cubic coefficients. -/
def ellipticLevelProjection (I : E) (hI : I ^ 2 = -1) :
    EllipticProductBase E κ →ₐ[E] EllipticLevelBase E κ :=
  IsLocalization.Away.liftAlgHom (ellipticProductDiscriminant E κ)
    (f := aeval (fun ij : κ × Fin 2 => ellipticLevelCoefficient I ij.1 ij.2))
    (ellipticLevelDiscriminant_eval_isUnit I hI)

@[simp] theorem ellipticLevelProjection_coefficient (I : E) (hI : I ^ 2 = -1)
    (i : κ) (j : Fin 2) :
    ellipticLevelProjection I hI (ellipticProductCoefficient E i j) =
      ellipticLevelCoefficient I i j := by
  simp [ellipticLevelProjection, ellipticProductCoefficient, affinePolynomialOpenCoord]

end Bertrand325
