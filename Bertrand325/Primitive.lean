module

public import Bertrand325.Nomes
import Mathlib.Tactic

public section

open scoped UpperHalfPlane

namespace Bertrand325

/-- A primitive integral upper triangular representative of the positive
rational affine map between the two lifts. Its determinant is `A * D`. -/
theorem primitive_affine_of_dependent {τ σ : ℍ}
    (h : MultiplicativelyDependent (nome τ) (nome σ)) :
    ∃ A B D : ℤ, 0 < A ∧ 0 < D ∧ Int.gcd (Int.gcd A B : ℤ) D = 1 ∧
      (D : ℂ) * (σ : ℂ) = (A : ℂ) * (τ : ℂ) + (B : ℂ) := by
  obtain ⟨a,b,hn,h⟩ := h
  obtain ⟨k,hk⟩ := (nome_relation_iff τ σ a b).mp h
  have him : (a : ℝ) * τ.im + (b : ℝ) * σ.im = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hk
  have hb : b ≠ 0 := by
    intro h0
    have ha : a ≠ 0 := hn.resolve_right (not_ne_iff.mpr h0)
    simp [h0, τ.im_pos.ne', (show (a : ℝ) ≠ 0 by exact_mod_cast ha)] at him
  have lift (a b k : ℤ) (hb : 0 < b)
      (hrel : (a : ℂ) * (τ : ℂ) + (b : ℂ) * (σ : ℂ) = (k : ℂ)) :
      ∃ A B D : ℤ, 0 < A ∧ 0 < D ∧ Int.gcd (Int.gcd A B : ℤ) D = 1 ∧
        (D : ℂ) * (σ : ℂ) = (A : ℂ) * (τ : ℂ) + (B : ℂ) := by
    let n := Int.gcd (-a) k
    have hg : 0 < Int.gcd (n : ℤ) b := Int.gcd_pos_of_ne_zero_right _ hb.ne'
    obtain ⟨n', d, hg1, hn', hbd⟩ := Int.exists_gcd_one hg
    let g : ℤ := (Int.gcd (n : ℤ) b : ℤ)
    have hgpos : 0 < g := by
      change (0 : ℤ) < ((Int.gcd (n : ℤ) b : ℕ) : ℤ)
      exact_mod_cast hg
    have hdvd : g ∣ (n : ℤ) := Int.gcd_dvd_left _ _
    have haD : g ∣ -a := hdvd.trans (Int.gcd_dvd_left _ _)
    have hkD : g ∣ k := hdvd.trans (Int.gcd_dvd_right _ _)
    obtain ⟨c, hc⟩ := haD
    obtain ⟨e, he⟩ := hkD
    have hcd : Int.gcd (Int.gcd c e : ℤ) d = 1 := by
      have hh : n' = (Int.gcd c e : ℤ) := by
        apply (mul_left_inj' hgpos.ne').mp
        change n' * (Int.gcd (n : ℤ) b : ℤ) = (Int.gcd c e : ℤ) * g
        rw [← hn', mul_comm (Int.gcd c e : ℤ) g]
        change (Int.gcd (-a) k : ℤ) = g * (Int.gcd c e : ℤ)
        rw [hc, he, Int.gcd_mul_left]
        simp [Int.natAbs_of_nonneg hgpos.le]
      simpa [hh] using hg1
    have hdc : 0 < d := by
      apply pos_of_mul_pos_left (b := g) _ hgpos.le
      rw [← hbd]
      exact hb
    have rel : (d : ℂ) * (σ : ℂ) = (c : ℂ) * (τ : ℂ) + (e : ℂ) := by
      have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast hgpos.ne'
      apply (mul_left_inj' hgC).mp
      have hcC : -(a : ℂ) = (g : ℂ) * (c : ℂ) := by exact_mod_cast hc
      have heC : (k : ℂ) = (g : ℂ) * (e : ℂ) := by exact_mod_cast he
      have hdC : (b : ℂ) = (d : ℂ) * (g : ℂ) := by exact_mod_cast hbd
      linear_combination hrel + hcC * (τ : ℂ) + heC - hdC * (σ : ℂ)
    have hr : (d : ℝ) * σ.im = (c : ℝ) * τ.im := by
      simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im rel
    have hcp : 0 < (c : ℝ) := pos_of_mul_pos_left
      (hr ▸ mul_pos (by exact_mod_cast hdc) σ.im_pos) τ.im_pos.le
    exact ⟨c,e,d,by exact_mod_cast hcp,hdc,hcd,rel⟩
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · apply lift (-a) (-b) (-k) (by omega)
    push_cast
    linear_combination -hk
  · exact lift a b k hpos hk

end Bertrand325
