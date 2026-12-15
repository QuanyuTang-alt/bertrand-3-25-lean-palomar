module

public import Bertrand325.EllipticFourTorsion
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

private theorem zsmul_two_torsion_emod {G : Type} [AddCommGroup G] {T : G}
    (hT : (2 : ℤ) • T = 0) (m : ℤ) :
    m • T = (m % 2) • T := by
  have hm : (m / 2) * 2 + m % 2 = m := by
    simpa only [Int.mul_comm (2 : ℤ) (m / 2)] using Int.mul_ediv_add_emod m 2
  calc
    m • T = ((m / 2) * 2 + m % 2) • T := congrArg (fun n : ℤ => n • T) hm.symm
    _ = (m % 2) • T := by rw [add_zsmul, mul_zsmul, hT, zsmul_zero, zero_add]

private theorem two_torsion_pair_relation {G : Type} [AddCommGroup G] {U V : G}
    (h₂U : (2 : ℤ) • U = 0) (h₂V : (2 : ℤ) • V = 0)
    (hU : U ≠ 0) (hV : V ≠ 0) (hUV : U + V ≠ 0)
    {m n : ℤ} (h : m • U + n • V = 0) :
    (2 : ℤ) ∣ m ∧ (2 : ℤ) ∣ n := by
  rw [zsmul_two_torsion_emod h₂U, zsmul_two_torsion_emod h₂V] at h
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
    rcases Int.emod_two_eq_zero_or_one n with hn | hn
  · exact ⟨Int.dvd_iff_emod_eq_zero.mpr hm, Int.dvd_iff_emod_eq_zero.mpr hn⟩
  · exact (hV (by simpa only [hm, hn, zero_zsmul, one_zsmul, zero_add] using h)).elim
  · exact (hU (by simpa only [hm, hn, zero_zsmul, one_zsmul, add_zero] using h)).elim
  · exact (hUV (by simpa only [hm, hn, one_zsmul] using h)).elim

/-- The two halves of different labelled roots have exactly the relations
of a basis of `(ℤ/4ℤ)²`. Together with the generation theorem, this
characterizes the full level-four marking in the affine group. -/
theorem split_short_halves_relation_iff {F : Type} [Field F] [DecidableEq F] [NeZero (2 : F)]
    {W : WeierstrassCurve.Affine F} {u v w : F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (hsum : u + v + w = 0) (huv : u ≠ v)
    (hu : W.Nonsingular u 0) (hv : W.Nonsingular v 0) (hw : W.Nonsingular w 0)
    (P Q : W.Point) (hP : (2 : ℕ) • P = WeierstrassCurve.Affine.Point.some u 0 hu)
    (hQ : (2 : ℕ) • Q = WeierstrassCurve.Affine.Point.some v 0 hv) (m n : ℤ) :
    m • P + n • Q = 0 ↔ (4 : ℤ) ∣ m ∧ (4 : ℤ) ∣ n := by
  let U := WeierstrassCurve.Affine.Point.some u 0 hu
  let V := WeierstrassCurve.Affine.Point.some v 0 hv
  have hPu : (2 : ℤ) • P = U := by
    change ((2 : ℕ) : ℤ) • P = U
    rw [natCast_zsmul]
    exact hP
  have hQv : (2 : ℤ) • Q = V := by
    change ((2 : ℕ) : ℤ) • Q = V
    rw [natCast_zsmul]
    exact hQ
  have h₂U : (2 : ℤ) • U = 0 := by
    change ((2 : ℕ) : ℤ) • U = 0
    rw [natCast_zsmul]
    exact split_short_root_double_eq_zero h₁ h₃ hu
  have h₂V : (2 : ℤ) • V = 0 := by
    change ((2 : ℕ) : ℤ) • V = 0
    rw [natCast_zsmul]
    exact split_short_root_double_eq_zero h₁ h₃ hv
  have hU : U ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hu
  have hV : V ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hv
  have hUV : U + V ≠ 0 := by
    change WeierstrassCurve.Affine.Point.some u 0 hu +
      WeierstrassCurve.Affine.Point.some v 0 hv ≠ 0
    rw [split_short_root_add h₁ h₂ h₃ hsum huv hu hv hw]
    exact WeierstrassCurve.Affine.Point.some_ne_zero hw
  have hcomm (a b : ℤ) (Z : W.Point) : a • (b • Z) = b • (a • Z) := by
    rw [← mul_zsmul, ← mul_zsmul, mul_comm a b]
  constructor
  · intro h
    have hd : (2 : ℤ) • (m • P + n • Q) = 0 := by rw [h, zsmul_zero]
    rw [zsmul_add, hcomm 2 m, hcomm 2 n, hPu, hQv] at hd
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := two_torsion_pair_relation h₂U h₂V hU hV hUV hd
    rw [ha, hb, mul_comm 2 a, mul_comm 2 b] at h
    simp only [mul_zsmul, hPu, hQv] at h
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := two_torsion_pair_relation h₂U h₂V hU hV hUV h
    exact ⟨⟨c, by rw [ha, hc]; ring⟩, ⟨d, by rw [hb, hd]; ring⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have h₄P : (4 : ℤ) • P = 0 := by
      change ((2 : ℤ) * 2) • P = 0
      rw [mul_zsmul, hPu, h₂U]
    have h₄Q : (4 : ℤ) • Q = 0 := by
      change ((2 : ℤ) * 2) • Q = 0
      rw [mul_zsmul, hQv, h₂V]
    rw [ha, hb, mul_comm 4 a, mul_comm 4 b]
    simp only [mul_zsmul, h₄P, h₄Q, zsmul_zero, zero_add]

end Bertrand325
