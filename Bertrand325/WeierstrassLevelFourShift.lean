module

public import Bertrand325.WeierstrassLevelFourChange
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry UpperHalfPlane MatrixGroups Matrix
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- The first ordinary-period column determines a rational shift. If both
level-four points agree, this shift is the image of an integral matrix
congruent to the identity modulo four. -/
theorem levelFourShift_of_firstPeriodColumn {S : Scheme.{0}} (C : Cubic S) (b : S.pt ℂ)
    {τ σ : ℍ} {w v : ℂ} (hτ : C.Pattern b τ w) (hσ : C.Pattern b σ v)
    (hfirst : C.e b (w * (τ : ℂ) / 4) = C.e b (v * (σ : ℂ) / 4))
    (hsecond : C.e b (w / 4) = C.e b (v / 4))
    (M : GL (Fin 2) ℚ)
    (hM : Matrix.mulVec (M.val.map (algebraMap ℚ ℂ)) ![w * (τ : ℂ), w] =
      ![v * (σ : ℂ), v]) :
    ∃ G : GL (Fin 2) ℤ,
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) G = M ∧
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) G = 1 := by
  obtain ⟨g, hg, hden, hmod⟩ := cubicPattern_levelFour_change C b hτ hσ hfirst hsecond
  have hwv : w * denom g τ = v := by
    rw [hden, ← mul_assoc, mul_inv_cancel₀ hτ.ne, one_mul]
  have hγ : Matrix.mulVec (g.val.map (algebraMap ℤ ℂ)) ![w * (τ : ℂ), w] =
      ![v * (σ : ℂ), v] := by
    funext i
    fin_cases i
    all_goals simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    · change (g 0 0 : ℂ) * (w * (τ : ℂ)) + (g 0 1 : ℂ) * w = _
      calc
        _ = w * ((g 0 0 : ℂ) * (τ : ℂ) + (g 0 1 : ℂ)) := by ring
        _ = v * (σ : ℂ) := by rw [← denom_mul, hg, ← mul_assoc, hwv]
    · change (g 1 0 : ℂ) * (w * (τ : ℂ)) + (g 1 1 : ℂ) * w = _
      calc
        _ = w * ((g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)) := by ring
        _ = v := by rw [← denom_SL, hwv]
  have hmat (i : Fin 2) : (g i 0 : ℚ) = M.val i 0 ∧ (g i 1 : ℚ) = M.val i 1 := by
    have hrow := congrFun (hγ.trans hM.symm) i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hrow
    have e : (g i 0 : ℂ) * (τ : ℂ) + (g i 1 : ℂ) =
        ((M.val i 0 : ℚ) : ℂ) * (τ : ℂ) + ((M.val i 1 : ℚ) : ℂ) := by
      apply mul_left_cancel₀ hτ.ne
      change (g i 0 : ℂ) * (w * (τ : ℂ)) + (g i 1 : ℂ) * w =
        ((M.val i 0 : ℚ) : ℂ) * (w * (τ : ℂ)) + ((M.val i 1 : ℚ) : ℂ) * w at hrow
      linear_combination hrow
    have e' : (((g i 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((g i 1 : ℤ) : ℝ) : ℂ) =
        (((M.val i 0 : ℚ) : ℝ) : ℂ) * (τ : ℂ) + (((M.val i 1 : ℚ) : ℝ) : ℂ) := by
      push_cast
      exact e
    obtain ⟨e₀, e₁⟩ := indep_real τ e'
    exact ⟨by exact_mod_cast e₀, by exact_mod_cast e₁⟩
  refine ⟨Matrix.SpecialLinearGroup.toGL g, Units.ext ?_, Units.ext ?_⟩
  · change g.val.map (Int.castRingHom ℚ) = M.val
    ext i j
    fin_cases j
    · exact (hmat i).1
    · exact (hmat i).2
  · exact hmod

end Bertrand325
