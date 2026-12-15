module

public import Bertrand325.WeierstrassTorsionLabelChange
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry UpperHalfPlane MatrixGroups Matrix
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- The ordinary-period column identifies the rational picture of its
given congruence transformation. -/
theorem levelFourShift_of_modularPeriodColumn {τ σ : ℍ} {w v : ℂ} (hw : w ≠ 0)
    (g : SL(2, ℤ)) (hg : g • τ = σ) (hden : denom g τ = w⁻¹ * v)
    (hmod : g.val.map (Int.cast : ℤ → ZMod 4) = 1)
    (M : GL (Fin 2) ℚ)
    (hM : Matrix.mulVec (M.val.map (algebraMap ℚ ℂ)) ![w * (τ : ℂ), w] =
      ![v * (σ : ℂ), v]) :
    ∃ G : GL (Fin 2) ℤ,
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) G = M ∧
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) G = 1 := by
  have hwv : w * denom g τ = v := by
    rw [hden, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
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
      apply mul_left_cancel₀ hw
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

/-- Two level bases transported as labelled sections certify the actual
integral congruence of the period-coordinate shift. -/
theorem levelFourShift_of_fixedLevelBasis {S : Scheme.{0}} (C : Cubic S) (b : S.pt ℂ)
    {τ σ : ℍ} {w v : ℂ} (hτ : C.Pattern b τ w) (hσ : C.Pattern b σ v)
    (L : Matrix (Fin 2) (Fin 2) ℤ)
    (hL : IsUnit (L.map (Int.castRingHom (ZMod 4))))
    (hsections : ∀ j, C.e b (w * ((L j 0 : ℂ) * (τ : ℂ) + (L j 1 : ℂ)) / 4) =
      C.e b (v * ((L j 0 : ℂ) * (σ : ℂ) + (L j 1 : ℂ)) / 4))
    (M : GL (Fin 2) ℚ)
    (hM : M.val.map (algebraMap ℚ ℂ) *ᵥ ![w * (τ : ℂ),w] = ![v * (σ : ℂ),v]) :
    ∃ G : GL (Fin 2) ℤ,
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) G = M ∧
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) G = 1 := by
  obtain ⟨g,hg,hden,hmod⟩ := cubicPattern_levelFour_change_of_basis C b hτ hσ L hL hsections
  exact levelFourShift_of_modularPeriodColumn hτ.ne g hg hden hmod M hM

end Bertrand325
