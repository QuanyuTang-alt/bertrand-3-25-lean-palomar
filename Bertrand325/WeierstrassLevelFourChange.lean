module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Unif
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open scoped Matrix

/-- Two positively oriented period frames of the same cubic that give the
same two marked level-four points differ by a matrix congruent to identity. -/
theorem cubicPattern_levelFour_change {S : Scheme.{0}} (C : Cubic S) (b : S.pt ℂ)
    {τ σ : ℍ} {w v : ℂ} (hτ : C.Pattern b τ w) (hσ : C.Pattern b σ v)
    (hfirst : C.e b (w * (τ : ℂ) / 4) = C.e b (v * (σ : ℂ) / 4))
    (hsecond : C.e b (w / 4) = C.e b (v / 4)) :
    ∃ g : SL(2, ℤ), g • τ = σ ∧ denom g τ = w⁻¹ * v ∧
      g.val.map (Int.cast : ℤ → ZMod 4) = 1 := by
  obtain ⟨g, hg, hden⟩ := (hσ.trans hτ.inv).modular
  have hwv : w * denom g τ = v := by
    rw [hden, ← mul_assoc, mul_inv_cancel₀ hτ.ne, one_mul]
  have hg₀ : w * ((g 0 0 : ℂ) * (τ : ℂ) + (g 0 1 : ℂ)) = v * (σ : ℂ) := by
    rw [← denom_mul, hg, ← mul_assoc, hwv]
  have hg₁ : w * ((g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)) = v := by
    rw [← denom_SL, hwv]
  have hsub₀ :
      (((1 - g 0 0 : ℤ) : ℂ) * (τ : ℂ) + ((-g 0 1 : ℤ) : ℂ)) / 4 ∈ lat τ := by
    apply (hτ.mem _).mp
    convert C.e_eq.mp hfirst using 1
    rw [← hg₀]
    push_cast
    ring
  have hsub₁ :
      (((-g 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((1 - g 1 1 : ℤ) : ℂ)) / 4 ∈ lat τ := by
    apply (hτ.mem _).mp
    convert C.e_eq.mp hsecond using 1
    rw [← hg₁]
    push_cast
    ring
  obtain ⟨hd₀, hd₁⟩ := (tors_mem τ (1 - g 0 0) (-g 0 1) 4 (by decide)).mp hsub₀
  obtain ⟨hd₂, hd₃⟩ := (tors_mem τ (-g 1 0) (1 - g 1 1) 4 (by decide)).mp hsub₁
  have z₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd (1 - g 0 0) 4).mpr hd₀
  have z₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd (-g 0 1) 4).mpr hd₁
  have z₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd (-g 1 0) 4).mpr hd₂
  have z₃ := (ZMod.intCast_zmod_eq_zero_iff_dvd (1 - g 1 1) 4).mpr hd₃
  push_cast at z₀ z₁ z₂ z₃
  have h₀ : (g 0 0 : ZMod 4) = 1 := (sub_eq_zero.mp z₀).symm
  have h₁ : (g 0 1 : ZMod 4) = 0 := neg_eq_zero.mp z₁
  have h₂ : (g 1 0 : ZMod 4) = 0 := neg_eq_zero.mp z₂
  have h₃ : (g 1 1 : ZMod 4) = 1 := (sub_eq_zero.mp z₃).symm
  refine ⟨g, hg, hden, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀, h₁, h₂, h₃, Matrix.one_apply]

end Bertrand325

