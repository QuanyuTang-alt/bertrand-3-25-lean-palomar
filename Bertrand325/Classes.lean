module

public import Bertrand325.Nomes
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

/-- The punctured complex unit disc, the domain of the argument equivalence. -/
def NomeDisc := {q : ℂ // q ≠ 0 ∧ ‖q‖ < 1}

private lemma zpow_eq_one_of_disc {q : ℂ} (hq : ‖q‖ < 1) {n : ℤ}
    (h : q ^ n = 1) : n = 0 := by
  apply (zpow_eq_one_iff_right₀ (norm_nonneg q) hq.ne).mp
  simpa only [norm_zpow, norm_one] using congrArg norm h

/-- In the open unit disc neither exponent in a nontrivial relation can vanish. -/
theorem exponents_ne_zero {x y : NomeDisc} {a b : ℤ}
    (hn : a ≠ 0 ∨ b ≠ 0) (h : (x.val : ℂ) ^ a * y.val ^ b = 1) :
    a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha
    have hb := zpow_eq_one_of_disc y.property.2 (by simpa [ha] using h)
    exact hn.elim (fun h => h ha) (fun h => h hb)
  · intro hb
    have ha := zpow_eq_one_of_disc x.property.2 (by simpa [hb] using h)
    exact hn.elim (fun h => h ha) (fun h => h hb)

/-- Multiplicative dependence is an equivalence on the punctured unit disc. -/
theorem nomeDependence_equivalence : Equivalence
    (fun (x y : NomeDisc) => MultiplicativelyDependent x.val y.val) := by
  constructor
  · intro x
    exact ⟨1, -1, Or.inl (by decide), by simp [x.property.1]⟩
  · rintro x y ⟨a, b, hn, h⟩
    exact ⟨b, a, hn.symm, by simpa [mul_comm] using h⟩
  · rintro x y z ⟨a, b, hn, h⟩ ⟨c, d, hm, k⟩
    have ha := (exponents_ne_zero (x := x) (y := y) hn h).1
    have hc := (exponents_ne_zero (x := y) (y := z) hm k).1
    refine ⟨a * c, -(d * b), Or.inl (mul_ne_zero ha hc), ?_⟩
    have h₁ := congrArg (fun w : ℂ => w ^ c) h
    have h₂ := congrArg (fun w : ℂ => w ^ (-b)) k
    simp only [mul_zpow, one_zpow, ← zpow_mul] at h₁ h₂
    have hy : y.val ^ (c * -b) = (y.val ^ (b * c))⁻¹ := by
      rw [mul_neg, mul_comm c b, zpow_neg]
    have hz : z.val ^ (d * -b) = z.val ^ (-(d * b)) := by rw [mul_neg]
    rw [hy, hz] at h₂
    calc
      x.val ^ (a*c) * z.val ^ (-(d*b)) =
          (x.val ^ (a*c) * y.val ^ (b*c)) * ((y.val ^ (b*c))⁻¹ * z.val ^ (-(d*b))) := by
            rw [mul_assoc, ← mul_assoc (y.val ^ (b*c)), mul_inv_cancel₀ (zpow_ne_zero _ y.property.1), one_mul]
      _ = 1 := by rw [h₁, h₂, one_mul]

/-- The quotient whose finite sample classes are counted by the main theorem. -/
def nomeSetoid : Setoid NomeDisc := ⟨_, nomeDependence_equivalence⟩

end Bertrand325
