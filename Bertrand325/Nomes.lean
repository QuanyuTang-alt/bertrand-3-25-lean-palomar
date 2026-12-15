module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Tactic

@[expose] public noncomputable section

open scoped UpperHalfPlane

namespace Bertrand325

/-- The positive generator of the exponential kernel. -/
def theta : ℂ := 2 * (Real.pi : ℂ) * Complex.I

lemma theta_ne_zero : theta ≠ 0 := by
  unfold theta
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- The standard nome of a point in the upper half-plane. -/
def nome (τ : ℍ) : ℂ := Complex.exp (theta * (τ : ℂ))

theorem nome_ne_zero (τ : ℍ) : nome τ ≠ 0 := Complex.exp_ne_zero _

theorem norm_nome_lt_one (τ : ℍ) : ‖nome τ‖ < 1 := by
  rw [nome, Complex.norm_exp, ← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  have him := τ.im_pos
  simp [theta, Complex.mul_re, Complex.mul_im]
  positivity

/-- Every nonzero point of the open unit disc has a lift to the upper half-plane. -/
theorem exists_nome_lift {q : ℂ} (h₀ : q ≠ 0) (h₁ : ‖q‖ < 1) : ∃ τ : ℍ, nome τ = q := by
  have hlog : (Complex.log q).re < 0 := by
    rw [Complex.log_re]
    exact Real.log_neg (norm_pos_iff.mpr h₀) h₁
  let z : ℂ := Complex.log q / theta
  have hz : theta * z = Complex.log q := by
    dsimp only [z]
    rw [mul_comm, div_mul_cancel₀ _ theta_ne_zero]
  have hz' : (theta * z).re = -(2 * Real.pi * z.im) := by
    simp [theta, Complex.mul_re, Complex.mul_im]
  have hpos : 0 < z.im := by
    have hprod : 0 < (2 * Real.pi) * z.im := by
      rw [← hz, hz'] at hlog
      linarith
    exact pos_of_mul_pos_right hprod (by positivity)
  exact ⟨⟨z, hpos⟩, by rw [nome]; change Complex.exp (theta * z) = q; rw [hz, Complex.exp_log h₀]⟩

/-- A nontrivial multiplicative relation, with both exponents allowed to be negative. -/
def MultiplicativelyDependent (q₁ q₂ : ℂ) : Prop :=
  ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ q₁ ^ a * q₂ ^ b = 1

/-- The integer relation satisfied by any choices of lifts. -/
theorem nome_relation_iff (τ₁ τ₂ : ℍ) (a b : ℤ) :
    nome τ₁ ^ a * nome τ₂ ^ b = 1 ↔
      ∃ k : ℤ, (a : ℂ) * (τ₁ : ℂ) + (b : ℂ) * (τ₂ : ℂ) = (k : ℂ) := by
  rw [nome, nome, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add,
    Complex.exp_eq_one_iff]
  conv_lhs =>
    congr
    ext k
    rw [show ((a : ℂ) * (theta * (τ₁ : ℂ)) + (b : ℂ) * (theta * (τ₂ : ℂ))) =
      theta * ((a : ℂ) * (τ₁ : ℂ) + (b : ℂ) * (τ₂ : ℂ)) by ring,
      ← show theta = (2 * (Real.pi : ℂ) * Complex.I) from rfl, mul_comm (k : ℂ) theta,
      mul_right_inj' theta_ne_zero]

/-- A nontrivial relation gives a rational affine change of argument of positive slope. -/
theorem affine_of_dependent {τ₁ τ₂ : ℍ}
    (h : MultiplicativelyDependent (nome τ₁) (nome τ₂)) :
    ∃ r s : ℚ, 0 < r ∧ (τ₂ : ℂ) = (r : ℂ) * (τ₁ : ℂ) + (s : ℂ) := by
  obtain ⟨a, b, hab, h⟩ := h
  obtain ⟨k, hk⟩ := (nome_relation_iff τ₁ τ₂ a b).mp h
  have hi : (a : ℝ) * (τ₁ : ℂ).im + (b : ℝ) * (τ₂ : ℂ).im = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hk
  have hb : b ≠ 0 := by
    intro hb
    have ha : a ≠ 0 := hab.resolve_right (not_ne_iff.mpr hb)
    have hn : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    rw [hb] at hi
    simp only [Int.cast_zero, zero_mul, add_zero] at hi
    exact (mul_ne_zero hn τ₁.im_pos.ne') hi
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have heq : (τ₂ : ℂ) = ((-(a : ℚ) / b : ℚ) : ℂ) * (τ₁ : ℂ) + (((k : ℚ) / b : ℚ) : ℂ) := by
    push_cast
    apply (mul_right_inj' hbC).mp
    field_simp
    linear_combination hk
  refine ⟨-(a : ℚ) / b, (k : ℚ) / b, ?_, heq⟩
  have hreal : (τ₂ : ℂ).im = (((-(a : ℚ) / b : ℚ) : ℝ)) * (τ₁ : ℂ).im := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im heq
  have hmul : 0 < (((-(a : ℚ) / b : ℚ) : ℝ)) * (τ₁ : ℂ).im := hreal ▸ τ₂.im_pos
  exact_mod_cast (pos_of_mul_pos_left hmul τ₁.im_pos.le)

end Bertrand325
