module

public import Bertrand325.Nomes
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Tactic

@[expose] public noncomputable section

open scoped UpperHalfPlane MatrixGroups
open EisensteinSeries ModularForm

namespace Bertrand325

/-- The genuine lattice with period basis `1, τ`. -/
def nomePeriodPair (τ : ℍ) : PeriodPair :=
  ⟨1, (τ : ℂ), LinearIndependent.pair_iff.mpr fun a b h => by
    have hi : b * τ.im = 0 := by
      simpa [Complex.add_im, Complex.smul_im] using congrArg Complex.im h
    have hb := (mul_eq_zero.mp hi).resolve_right τ.im_pos.ne'
    have ha : a = 0 := by
      simpa [hb, Complex.add_re, Complex.smul_re] using congrArg Complex.re h
    exact ⟨ha, hb⟩⟩

/-- Reindex the lattice sum by the two integer coordinates, then use mathlib's
normalization of the level-one Eisenstein series. -/
theorem nomePeriodPair_G (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (nomePeriodPair τ).G k = 2 * riemannZeta k * E hk τ := by
  let L := nomePeriodPair τ
  let e : (Fin 2 → ℤ) ≃ L.lattice :=
    (finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ) |>.trans L.latticeEquivProd.toEquiv.symm
  have hsum : L.G k = ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
    unfold PeriodPair.G
    rw [← e.tsum_eq]
    apply tsum_congr
    intro v
    have hv : (e v : ℂ) = (v 1 : ℂ) * L.ω₁ + (v 0 : ℂ) * L.ω₂ :=
      L.latticeEquiv_symm_apply (v 1, v 0)
    rw [hv]
    simp only [L, nomePeriodPair, mul_one, eisSummand, zpow_neg, zpow_natCast]
    rw [add_comm]
  rw [hsum, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk]
  have he : E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := rfl
  rw [he]
  ring

/-- The invariant of weight four of the actual period lattice. -/
theorem nomePeriodPair_g2 (τ : ℍ) :
    (nomePeriodPair τ).g₂ = (4 / 3 : ℂ) * (Real.pi : ℂ)^4 * E₄ τ := by
  rw [PeriodPair.g₂, nomePeriodPair_G τ (by decide : 3 ≤ 4)]
  change 60 * (2 * riemannZeta (4 : ℂ) * E₄ τ) = _
  rw [riemannZeta_four]
  ring

private theorem zeta_six : riemannZeta (6 : ℂ) = (Real.pi : ℂ)^6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by decide : (3 : ℕ) ≠ 0)
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel] at h ⊢
  linear_combination h

/-- The invariant of weight six of the actual period lattice. -/
theorem nomePeriodPair_g3 (τ : ℍ) :
    (nomePeriodPair τ).g₃ = (8 / 27 : ℂ) * (Real.pi : ℂ)^6 * E₆ τ := by
  rw [PeriodPair.g₃, nomePeriodPair_G τ (by decide : 3 ≤ 6)]
  change 140 * (2 * riemannZeta (6 : ℂ) * E₆ τ) = _
  rw [zeta_six]
  ring

end Bertrand325
