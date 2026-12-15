module
public import Bertrand325.Nomes
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public noncomputable section

open scoped Topology Interval
open Set Filter MeasureTheory
namespace Bertrand325

/-- The exponential lift of the straight segment from zero to `L`. -/
def kummerPath (L : ℂ) : Path 1 (Complex.exp L) where
  toFun t := Complex.exp ((t.val : ℂ) * L)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The logarithmic differential `dz/z` on the punctured complex line. -/
def logarithmicDifferential (z : ℂ) : ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ z⁻¹

/-- The actual analytic path avoids the pole at zero. -/
theorem kummerPath_ne_zero (L : ℂ) (t : unitInterval) : kummerPath L t ≠ 0 :=
  Complex.exp_ne_zero _

/-- Integration of the logarithmic differential along the specified Kummer path.
The argument does not use a choice of branch of the principal logarithm. -/
theorem kummerPath_curveIntegral (L : ℂ) :
    curveIntegral logarithmicDifferential (kummerPath L) = L := by
  let f : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * L)
  have hdf (t : ℝ) : HasDerivAt f (Complex.exp ((t : ℂ) * L) * L) t := by
    have h : HasDerivAt (fun z : ℂ => Complex.exp (z * L))
        (Complex.exp ((t : ℂ) * L) * L) (t : ℂ) :=
      by simpa only [id_eq, one_mul] using ((hasDerivAt_id (t : ℂ)).mul_const L).cexp
    exact h.comp_ofReal
  rw [curveIntegral_eq_intervalIntegral_deriv]
  conv_rhs => rw [← show (∫ _ : ℝ in 0..1, L) = L by simp]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (by measurability : MeasurableSet (Ioo (0 : ℝ) 1))] with t ht
  have he : (kummerPath L).extend =ᶠ[𝓝 t] f := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (kummerPath L).extend_apply ⟨hs.1.le, hs.2.le⟩
  rw [he.eq_of_nhds, he.deriv_eq, (hdf t).deriv]
  change (f t)⁻¹ * (f t * L) = L
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]

/-- Specializing the integral to the positive Tate loop gives `2πi`. -/
theorem tateLoop_curveIntegral :
    curveIntegral logarithmicDifferential (kummerPath theta) = theta := kummerPath_curveIntegral theta

end Bertrand325
