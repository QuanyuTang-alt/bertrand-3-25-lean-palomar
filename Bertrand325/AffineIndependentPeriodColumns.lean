module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Matrix

namespace Bertrand325

theorem affine_period_conj_ne (τ : UpperHalfPlane) : (τ : ℂ) - star (τ : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  change (τ : ℂ).im - (-(τ : ℂ).im) = 0 at hi
  have ht := τ.im_pos
  change 0 < (τ : ℂ).im at ht
  linarith

theorem eq_top_of_invperiod_conj_mem (τ : UpperHalfPlane)
    {S : Submodule ℂ (Fin 2 → ℂ)} (h : ![1, (τ : ℂ)] ∈ S)
    (hc : ![1, star (τ : ℂ)] ∈ S) : S = ⊤ := by
  apply top_unique
  intro v _
  let d := (τ : ℂ) - star (τ : ℂ)
  let a := (v 1 - star (τ : ℂ) * v 0) / d
  let b := ((τ : ℂ) * v 0 - v 1) / d
  have hv : a • (![1, (τ : ℂ)] : Fin 2 → ℂ) +
      b • (![1, star (τ : ℂ)] : Fin 2 → ℂ) = v := by
    funext i
    fin_cases i
    · change a * 1 + b * 1 = v 0
      simp only [mul_one, a, b, d]
      rw [← add_div]
      apply (div_eq_iff (affine_period_conj_ne τ)).mpr
      ring
    · change a * (τ : ℂ) + b * star (τ : ℂ) = v 1
      simp only [a, b, d]
      rw [mul_comm (_ / _) (τ : ℂ), mul_comm (_ / _) (star (τ : ℂ)),
        ← mul_div_assoc, ← mul_div_assoc, ← add_div]
      apply (div_eq_iff (affine_period_conj_ne τ)).mpr
      ring
  rw [← hv]
  exact S.add_mem (S.smul_mem a h) (S.smul_mem b hc)

theorem eq_span_invperiod_of_disjoint (τ : UpperHalfPlane)
    {S T : Submodule ℂ (Fin 2 → ℂ)} (h : ![1, (τ : ℂ)] ∈ S)
    (hc : ![1, star (τ : ℂ)] ∈ T) (hd : Disjoint S T) :
    S = ℂ ∙ (![1, (τ : ℂ)] : Fin 2 → ℂ) := by
  let A := ℂ ∙ (![1, (τ : ℂ)] : Fin 2 → ℂ)
  let B := ℂ ∙ (![1, star (τ : ℂ)] : Fin 2 → ℂ)
  have h₁ : A ≤ S := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
  have h₂ : B ≤ T := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc)
  have hA : A ≤ A ⊔ B := le_sup_left
  have hB : B ≤ A ⊔ B := le_sup_right
  have hab : A ⊔ B = ⊤ := eq_top_of_invperiod_conj_mem τ
    (hA (Submodule.mem_span_singleton_self _))
    (hB (Submodule.mem_span_singleton_self _))
  apply le_antisymm _ h₁
  intro x hx
  have ht : x ∈ A ⊔ B := by rw [hab]; trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ht
  have hvs : v ∈ S := by
    simpa only [add_sub_cancel_left] using S.sub_mem hx (h₁ hu)
  have hv0 : v = 0 := Submodule.disjoint_def.mp hd v hvs (h₂ hv)
  simpa only [hv0, add_zero] using hu

end Bertrand325

#print axioms Bertrand325.eq_top_of_invperiod_conj_mem
#print axioms Bertrand325.eq_span_invperiod_of_disjoint
