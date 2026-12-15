module

public import Bertrand325.KummerCovering
public import Mathlib.FieldTheory.KummerExtension

@[expose] public noncomputable section

open scoped Classical

namespace Bertrand325

variable {K : Type*} [Field K] [Algebra K ℂ]

/-- The root torsor cocycle obtained by comparing the Galois-conjugate of the
actual branch of `a^(1/n)` with that branch. -/
def kummerGaloisRatio (L : ℂ) (n : ℕ) (σ : ℂ ≃ₐ[K] ℂ) : ℂ :=
  σ (kummerRoot L n) / kummerRoot L n

theorem kummerRoot_ne_zero (L : ℂ) (n : ℕ) : kummerRoot L n ≠ 0 :=
  Complex.exp_ne_zero _

theorem kummerGaloisRatio_pow {a : K} {L : ℂ} (hL : Complex.exp L = algebraMap K ℂ a)
    {n : ℕ} (hn : n ≠ 0) (σ : ℂ ≃ₐ[K] ℂ) : kummerGaloisRatio L n σ ^ n = 1 := by
  rw [kummerGaloisRatio, div_pow, ← map_pow, kummerRoot_pow L hn, hL, σ.commutes]
  exact div_self (hL ▸ Complex.exp_ne_zero L)

/-- The cocycle law uses the genuine action on roots of unity, not a trivialized action. -/
theorem kummerGaloisRatio_cocycle (L : ℂ) (n : ℕ) (σ τ : ℂ ≃ₐ[K] ℂ) :
    kummerGaloisRatio L n (τ.trans σ) =
      σ (kummerGaloisRatio L n τ) * kummerGaloisRatio L n σ := by
  simp only [kummerGaloisRatio, AlgEquiv.trans_apply, map_div₀]
  have hσ : σ (kummerRoot L n) ≠ 0 := (map_ne_zero σ).mpr (kummerRoot_ne_zero L n)
  field_simp [hσ, kummerRoot_ne_zero L n]

/-- The actual Galois cocycles commute with the power maps at all levels. -/
theorem kummerGaloisRatio_compatible (L : ℂ) {m n : ℕ} (hm : m ≠ 0) (σ : ℂ ≃ₐ[K] ℂ) :
    kummerGaloisRatio L (m * n) σ ^ m = kummerGaloisRatio L n σ := by
  simp only [kummerGaloisRatio, div_pow, ← map_pow, kummerRoot_compatible L hm]

/-- At positive levels the cocycle is represented by a power of the root
selected by the positive Tate loop. -/
theorem kummerGaloisRatio_cyclotomic {a : K} {L : ℂ} (hL : Complex.exp L = algebraMap K ℂ a)
    {n : ℕ} (hn : n ≠ 0) (σ : ℂ ≃ₐ[K] ℂ) :
    ∃ i < n, kummerRoot theta n ^ i = kummerGaloisRatio L n σ := by
  let _ : NeZero n := ⟨hn⟩
  exact (kummerRoot_theta_primitive hn).eq_pow_of_pow_eq_one (kummerGaloisRatio_pow hL hn σ)

end Bertrand325
