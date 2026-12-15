module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

/-- The two differentiated equations of a bivariate relation, evaluated
at a pair of points and scaled by the rational slope `slope` on the second branch.
The coefficients `fx`, …, `fyy` stand for the evaluated partial derivatives. -/
theorem transfer_derivatives_into_field (K : Subfield ℂ) {slope : ℚ}
    {fx fy fxx fxy fyy x1 x2 y1 y2 : ℂ}
    (hslope : slope ≠ 0) (hfy : fy ≠ 0)
    (hfxK : fx ∈ K) (hfyK : fy ∈ K) (hfxxK : fxx ∈ K)
    (hfxyK : fxy ∈ K) (hfyyK : fyy ∈ K) (hx1K : x1 ∈ K) (hx2K : x2 ∈ K)
    (h1 : fx * x1 + (slope : ℂ) * fy * y1 = 0)
    (h2 : fx * x2 + (slope : ℂ)^2 * fy * y2 + fxx * x1^2 +
      2 * (slope : ℂ) * fxy * x1 * y1 + (slope : ℂ)^2 * fyy * y1^2 = 0) :
    y1 ∈ K ∧ y2 ∈ K := by
  have hslopeK : (slope : ℂ) ∈ K := SubfieldClass.ratCast_mem K slope
  have hslopeC : (slope : ℂ) ≠ 0 := by exact_mod_cast hslope
  have hn1 := mul_ne_zero hslopeC hfy
  have hn2 := mul_ne_zero (pow_ne_zero 2 hslopeC) hfy
  have h1' : y1 = -(fx*x1) / ((slope : ℂ)*fy) := by
    apply (eq_div_iff hn1).mpr
    linear_combination h1
  have hy1 : y1 ∈ K := h1' ▸ K.div_mem (K.neg_mem (K.mul_mem hfxK hx1K))
    (K.mul_mem hslopeK hfyK)
  have h2' : y2 = -(fx*x2 + fxx*x1^2 + 2*(slope : ℂ)*fxy*x1*y1 +
      (slope : ℂ)^2*fyy*y1^2) / ((slope : ℂ)^2*fy) := by
    apply (eq_div_iff hn2).mpr
    linear_combination h2
  refine ⟨hy1, h2' ▸ K.div_mem (K.neg_mem ?_) (K.mul_mem (K.pow_mem hslopeK 2) hfyK)⟩
  exact K.add_mem (K.add_mem (K.add_mem (K.mul_mem hfxK hx2K)
      (K.mul_mem hfxxK (K.pow_mem hx1K 2)))
    (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (show (2 : ℂ) ∈ K by simpa only [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem) hslopeK) hfxyK) hx1K) hy1))
    (K.mul_mem (K.mul_mem (K.pow_mem hslopeK 2) hfyyK) (K.pow_mem hy1 2))

end Bertrand325
