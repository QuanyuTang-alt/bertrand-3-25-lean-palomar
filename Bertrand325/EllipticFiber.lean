module

public import Bertrand325.PeriodLattice
public import Bertrand325.ModularJ
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Tactic

@[expose] public noncomputable section

open scoped UpperHalfPlane
open ModularForm

namespace Bertrand325

/-- The usual monic equation for the lattice cubic after the substitution
`Y = y/2` in `y² = 4x³ - g₂ x - g₃`. -/
def periodCubic (L : PeriodPair) : WeierstrassCurve ℂ :=
  ⟨0, 0, 0, -L.g₂ / 4, -L.g₃ / 4⟩

/-- The algebraic discriminant of the monic model. -/
theorem periodCubic_discriminant (L : PeriodPair) :
    (periodCubic L).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  simp only [periodCubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- The algebraic discriminant and the modular discriminant have the exact
normalization dictated by the period lattice `ℤ + ℤτ`. -/
theorem nomePeriodCubic_discriminant (τ : ℍ) :
    (periodCubic (nomePeriodPair τ)).Δ = (2 * (Real.pi : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [periodCubic_discriminant, nomePeriodPair_g2, nomePeriodPair_g3,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem nomePeriodCubic_discriminant_ne_zero (τ : ℍ) :
    (periodCubic (nomePeriodPair τ)).Δ ≠ 0 := by
  rw [nomePeriodCubic_discriminant]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (ModularForm.discriminant_ne_zero τ)

instance (τ : ℍ) : (periodCubic (nomePeriodPair τ)).IsElliptic :=
  ⟨(isUnit_iff_ne_zero).mpr (nomePeriodCubic_discriminant_ne_zero τ)⟩

/-- The algebraic `j` of the monic lattice curve agrees with the modular `j`. -/
theorem periodCubic_j (τ : ℍ) : (periodCubic (nomePeriodPair τ)).j = j τ := by
  rw [WeierstrassCurve.j_eq, nomePeriodCubic_discriminant, j]
  have hc : (periodCubic (nomePeriodPair τ)).c₄ = (2 * (Real.pi : ℂ)) ^ 4 * E₄ τ := by
    simp only [periodCubic, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      nomePeriodPair_g2]
    ring
  rw [hc]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [ModularForm.discriminant_ne_zero τ]

/-- The Weierstrass functions give a nonsingular affine point of the lattice
cubic away from the poles. This is a point map, not yet a uniformization
isomorphism or a comparison of cohomology realizations. -/
theorem weierstrass_point_nonsingular (τ : ℍ) (z : ℂ)
    (hz : z ∉ (nomePeriodPair τ).lattice) :
    (periodCubic (nomePeriodPair τ)).toAffine.Nonsingular
      ((nomePeriodPair τ).weierstrassP z) ((nomePeriodPair τ).derivWeierstrassP z / 2) := by
  let L := nomePeriodPair τ
  apply ((periodCubic L).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (nomePeriodCubic_discriminant_ne_zero τ)).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [periodCubic, WeierstrassCurve.toAffine, zero_mul, add_zero]
  linear_combination (1 / 4 : ℂ) * L.derivWeierstrassP_sq z hz

end Bertrand325
