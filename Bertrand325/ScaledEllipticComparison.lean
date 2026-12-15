module

public import Bertrand325.ScaledPeriodLattice
public import Bertrand325.EllipticPeriodFields
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open scoped UpperHalfPlane

private theorem scaledZetaTerm (s : ℂ) (hs : s ≠ 0) {l : ℂ} (hl : l ≠ 0) (z : ℂ) :
    weierstrassZetaTerm (s * l) (s * z) = s⁻¹ * weierstrassZetaTerm l z := by
  by_cases hz : z = l
  · simp [hz, weierstrassZetaTerm]
  · have hzl : z - l ≠ 0 := sub_ne_zero.mpr hz
    have hs'_ : s * z - s * l ≠ 0 := by
      rw [← mul_sub]
      exact mul_ne_zero hs hzl
    unfold weierstrassZetaTerm
    field_simp [hs, hl, hzl, hs'_]

/-- Homogeneity of the actual Weierstrass zeta lattice series. -/
theorem scaled_weierstrassZeta (s : ℂ) (hs : s ≠ 0) (τ : ℍ) (z : ℂ) :
    weierstrassZeta (scaledPeriodPair s hs τ) (s * z) =
      s⁻¹ * weierstrassZeta (nomePeriodPair τ) z := by
  let e := scaledPeriodLatticeEquiv s hs τ
  have ht (l : (nomePeriodPair τ).lattice) :
      (if ((e l : ℂ) = 0) then 0 else weierstrassZetaTerm (e l) (s * z)) =
        s⁻¹ * (if (l : ℂ) = 0 then 0 else weierstrassZetaTerm l z) := by
    change (if (((scaledPeriodLatticeEquiv s hs τ) l : ℂ) = 0) then 0
      else weierstrassZetaTerm (scaledPeriodLatticeEquiv s hs τ l) (s * z)) = _
    rw [scaledPeriodLatticeEquiv_coe]
    by_cases hl : (l : ℂ) = 0
    · simp [hl]
    · rw [ite_eq_right (mul_ne_zero hs hl), ite_eq_right hl, scaledZetaTerm s hs hl]
  unfold weierstrassZeta
  rw [← e.tsum_eq]
  simp_rw [ht, tsum_mul_left]
  simp only [one_div, mul_inv, mul_add]

/-- The first actual quasi-period scales by the inverse scale. -/
theorem scaledQuasiPeriod_first (s : ℂ) (hs : s ≠ 0) (τ : ℍ) :
    let P := nomePeriodPair τ
    let Q := scaledPeriodPair s hs τ
    weierstrassQuasiPeriod Q ⟨Q.ω₁, Q.ω₁_mem_lattice⟩ =
      s⁻¹ * weierstrassQuasiPeriod P ⟨P.ω₁, P.ω₁_mem_lattice⟩ := by
  dsimp only
  rw [weierstrassQuasiPeriod_first, weierstrassQuasiPeriod_first]
  change 2 * weierstrassZeta (scaledPeriodPair s hs τ) (s / 2) =
    s⁻¹ * (2 * weierstrassZeta (nomePeriodPair τ) (1 / 2))
  rw [show s / (2 : ℂ) = s * (1 / 2) by ring, scaled_weierstrassZeta]
  ring

/-- The second actual quasi-period scales by the inverse scale. -/
theorem scaledQuasiPeriod_second (s : ℂ) (hs : s ≠ 0) (τ : ℍ) :
    let P := nomePeriodPair τ
    let Q := scaledPeriodPair s hs τ
    weierstrassQuasiPeriod Q ⟨Q.ω₂, Q.ω₂_mem_lattice⟩ =
      s⁻¹ * weierstrassQuasiPeriod P ⟨P.ω₂, P.ω₂_mem_lattice⟩ := by
  dsimp only
  rw [weierstrassQuasiPeriod_second, weierstrassQuasiPeriod_second]
  change 2 * weierstrassZeta (scaledPeriodPair s hs τ) (s * (τ : ℂ) / 2) =
    s⁻¹ * (2 * weierstrassZeta (nomePeriodPair τ) ((τ : ℂ) / 2))
  rw [show s * (τ : ℂ) / 2 = s * ((τ : ℂ) / 2) by ring, scaled_weierstrassZeta]
  ring

end Bertrand325
