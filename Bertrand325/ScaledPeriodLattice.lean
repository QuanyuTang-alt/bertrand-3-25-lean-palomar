module

public import Bertrand325.PeriodLattice
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open scoped UpperHalfPlane
open EisensteinSeries ModularForm

/-- Rescale both marked periods by a nonzero complex number. -/
def scaledPeriodPair (s : ℂ) (hs : s ≠ 0) (τ : ℍ) : PeriodPair := by
  let T : ℂ →ₗ[ℝ] ℂ := LinearMap.mul ℝ ℂ s
  have hT : Function.Injective T := by
    intro a b hab
    exact mul_left_cancel₀ hs (show s * a = s * b from hab)
  refine ⟨s, s * (τ : ℂ), ?_⟩
  have h := (nomePeriodPair τ).indep.map' T (LinearMap.ker_eq_bot.mpr hT)
  convert h using 1
  funext i
  fin_cases i
  · change s = s * 1
    exact (mul_one s).symm
  · rfl

/-- The actual bijection of lattices induced by common rescaling. -/
def scaledPeriodLatticeEquiv (s : ℂ) (hs : s ≠ 0) (τ : ℍ) :
    (nomePeriodPair τ).lattice ≃ (scaledPeriodPair s hs τ).lattice :=
  (nomePeriodPair τ).latticeEquivProd.toEquiv.trans
    (scaledPeriodPair s hs τ).latticeEquivProd.symm.toEquiv

@[simp] theorem scaledPeriodLatticeEquiv_coe (s : ℂ) (hs : s ≠ 0) (τ : ℍ)
    (l : (nomePeriodPair τ).lattice) :
    (scaledPeriodLatticeEquiv s hs τ l : ℂ) = s * (l : ℂ) := by
  let P := nomePeriodPair τ
  let Q := scaledPeriodPair s hs τ
  let m := P.latticeEquivProd l
  have hP := P.latticeEquiv_symm_apply (P.latticeEquivProd l)
  rw [LinearEquiv.symm_apply_apply] at hP
  change (l : ℂ) = (m.1 : ℂ) * 1 + (m.2 : ℂ) * (τ : ℂ) at hP
  have hQ : (scaledPeriodLatticeEquiv s hs τ l : ℂ) =
      (m.1 : ℂ) * s + (m.2 : ℂ) * (s * (τ : ℂ)) :=
    Q.latticeEquiv_symm_apply m
  rw [hQ, hP]
  ring

/-- Common scaling of the period basis multiplies the weight-`n` lattice sum
by the inverse `n`th power of the scale. -/
theorem scaledPeriodPair_G (s : ℂ) (hs : s ≠ 0) (τ : ℍ) (n : ℕ) :
    (scaledPeriodPair s hs τ).G n = (s ^ n)⁻¹ * (nomePeriodPair τ).G n := by
  let e := scaledPeriodLatticeEquiv s hs τ
  calc
    (scaledPeriodPair s hs τ).G n = ∑' l : (nomePeriodPair τ).lattice, ((e l : ℂ) ^ n)⁻¹ :=
      (e.tsum_eq _).symm
    _ = _ := by
      simp_rw [e, scaledPeriodLatticeEquiv_coe, mul_pow, mul_inv, PeriodPair.G, tsum_mul_left]

/-- The weight-four invariant of the period lattice with basis `s, sτ`. -/
theorem scaledPeriodPair_g2 (s : ℂ) (hs : s ≠ 0) (τ : ℍ) :
    (scaledPeriodPair s hs τ).g₂ =
      (4 / 3 : ℂ) * (Real.pi : ℂ) ^ 4 * E₄ τ / s ^ 4 := by
  rw [PeriodPair.g₂, scaledPeriodPair_G, div_eq_mul_inv, ← nomePeriodPair_g2,
    PeriodPair.g₂]
  ring

/-- The weight-six invariant of the period lattice with basis `s, sτ`. -/
theorem scaledPeriodPair_g3 (s : ℂ) (hs : s ≠ 0) (τ : ℍ) :
    (scaledPeriodPair s hs τ).g₃ =
      (8 / 27 : ℂ) * (Real.pi : ℂ) ^ 6 * E₆ τ / s ^ 6 := by
  rw [PeriodPair.g₃, scaledPeriodPair_G, div_eq_mul_inv, ← nomePeriodPair_g3,
    PeriodPair.g₃]
  ring

end Bertrand325
