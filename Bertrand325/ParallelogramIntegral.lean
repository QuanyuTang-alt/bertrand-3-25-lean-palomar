module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology Interval
open Set MeasureTheory
namespace Bertrand325

/-- The actual real affine parametrization of a complex parallelogram. -/
def complexParallelogram (u v : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

@[simp] theorem complexParallelogram_apply (u v : ℂ) (x : ℝ × ℝ) :
    complexParallelogram u v x = (x.1:ℂ)*u+(x.2:ℂ)*v := by
  simp [complexParallelogram,Complex.real_smul]

/-- Cauchy--Goursat on the actual affine parallelogram, with real parameter
coordinates. This is derived from Green's theorem, not assumed as an analytic input. -/
theorem parallelogram_integral_zero (F : ℂ → ℂ) (u v : ℂ) (a b c d : ℝ)
    (hF : ∀ x ∈ [[a,b]] ×ˢ [[c,d]], DifferentiableAt ℂ F (complexParallelogram u v x)) :
    u*(∫ t : ℝ in a..b, F ((t:ℂ)*u+(c:ℂ)*v))-
      u*(∫ t : ℝ in a..b, F ((t:ℂ)*u+(d:ℂ)*v))+
      v*(∫ s : ℝ in c..d, F ((b:ℂ)*u+(s:ℂ)*v))-
      v*(∫ s : ℝ in c..d, F ((a:ℂ)*u+(s:ℂ)*v)) = 0 := by
  let e := complexParallelogram u v
  let D := fun x : ℝ × ℝ ↦ ((fderiv ℂ F (e x)).restrictScalars ℝ).comp e
  let f := fun x : ℝ × ℝ ↦ v*F (e x)
  let g := fun x : ℝ × ℝ ↦ -u*F (e x)
  let df := fun x : ℝ × ℝ ↦ v • D x
  let dg := fun x : ℝ × ℝ ↦ -u • D x
  have hd (x : ℝ × ℝ) (hx : x ∈ [[a,b]] ×ˢ [[c,d]]) : HasFDerivAt (fun x ↦ F (e x)) (D x) x :=
    ((hF x hx).hasFDerivAt.restrictScalars ℝ).comp x e.hasFDerivAt
  have hf (x : ℝ × ℝ) (hx : x ∈ [[a,b]] ×ˢ [[c,d]]) : HasFDerivAt f (df x) x :=
    (hd x hx).const_smul v
  have hg (x : ℝ × ℝ) (hx : x ∈ [[a,b]] ×ˢ [[c,d]]) : HasFDerivAt g (dg x) x :=
    (hd x hx).const_smul (-u)
  have hzero (x : ℝ × ℝ) : df x (1,0)+dg x (0,1)=0 := by
    change v • (fderiv ℂ F (e x)) (e (1,0)) + (-u) • (fderiv ℂ F (e x)) (e (0,1)) = 0
    have he1 : e (1,0) = u := by simp [e]
    have he2 : e (0,1) = v := by simp [e]
    rw [he1,he2]
    have hu := (fderiv ℂ F (e x)).map_smul u (1:ℂ)
    have hv := (fderiv ℂ F (e x)).map_smul v (1:ℂ)
    simp only [smul_eq_mul,mul_one] at hu hv
    rw [hu,hv]
    simp only [smul_eq_mul]
    ring
  have hi : IntegrableOn (fun x ↦ df x (1,0)+dg x (0,1)) ([[a,b]] ×ˢ [[c,d]]) := by
    simp only [hzero]
    exact integrableOn_zero
  have hcF : ContinuousOn f ([[a,b]] ×ˢ [[c,d]]) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hcG : ContinuousOn g ([[a,b]] ×ˢ [[c,d]]) := fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
  have hs : Ioo (min a b) (max a b) ×ˢ Ioo (min c d) (max c d) ⊆ [[a,b]] ×ˢ [[c,d]] :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have he := integral2_divergence_prod_of_hasFDerivAt_off_countable f g df dg a c b d ∅ countable_empty
    hcF hcG (fun x hx ↦ hf x (hs hx.1)) (fun x hx ↦ hg x (hs hx.1)) hi
  simp only [hzero,intervalIntegral.integral_zero,f,g,e,complexParallelogram_apply,
    intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,neg_mul] at he
  linear_combination -he

end Bertrand325
