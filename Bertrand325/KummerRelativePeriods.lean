module

public import Bertrand325.KummerRelativeForms
public import Bertrand325.KummerIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

@[expose] public noncomputable section

open scoped LaurentPolynomial Interval
open LaurentPolynomial MeasureTheory

namespace Bertrand325

/-- The value of a global Laurent coefficient at the exponential path at time `t`. -/
def kummerEval (L : ℂ) (t : ℝ) : ℂ[T;T⁻¹] →+* ℂ :=
  eval₂ (RingHom.id ℂ) (Units.mk0 (Complex.exp ((t : ℂ) * L)) (Complex.exp_ne_zero _))

theorem kummerEval_monomial (L : ℂ) (t : ℝ) (n : ℤ) (c : ℂ) :
    kummerEval L t (C c * T n) = c * Complex.exp ((t : ℂ) * ((n : ℂ) * L)) := by
  rw [kummerEval, eval₂_C_mul_T]
  congr 1
  rw [show (t : ℂ) * ((n : ℂ) * L) = (n : ℂ) * ((t : ℂ) * L) by ring,
    Complex.exp_int_mul]
  exact Units.val_zpow_eq_zpow_val _ _

/-- The chain rule for a Laurent function pulled back along the exponential path.
The result is expressed using the actual Euler derivation of the coordinate ring. -/
theorem kummerEval_hasDerivAt (L : ℂ) (f : ℂ[T;T⁻¹]) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ kummerEval L s f)
      (kummerEval L t (laurentDifferential ℂ f) * L) t := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    have h := hf.add hg
    change HasDerivAt (fun s ↦ kummerEval L s f + kummerEval L s g) _ t at h
    simpa only [map_add, add_mul] using h
  | C_mul_T n c =>
    simp only [kummerEval_monomial]
    rw [← single_eq_C_mul_T, laurentDifferential_single, single_eq_C_mul_T,
      kummerEval_monomial]
    have h : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * ((n : ℂ) * L)))
        (Complex.exp ((t : ℂ) * ((n : ℂ) * L)) * ((n : ℂ) * L)) (t : ℂ) := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id (t : ℂ)).mul_const ((n : ℂ) * L)).cexp
    convert h.comp_ofReal.const_mul c using 1
    ring

theorem kummerEval_continuous (L : ℂ) (f : ℂ[T;T⁻¹]) :
    Continuous (fun t : ℝ ↦ kummerEval L t f) :=
  continuous_iff_continuousAt.mpr fun t ↦ (kummerEval_hasDerivAt L f t).continuousAt

theorem kummerEval_one_sub_zero (L : ℂ) (f : ℂ[T;T⁻¹]) :
    kummerEval L 1 f - kummerEval L 0 f =
      kummerEndpointDifference ℂ (Units.mk0 (Complex.exp L) (Complex.exp_ne_zero L)) f := by
  change kummerEval L 1 f - kummerEval L 0 f = _ - _
  congr 1
  · unfold kummerEval
    congr 2
    apply Units.ext
    simp
  · unfold kummerEval
    congr 2
    apply Units.ext
    simp

/-- The integral of an exact algebraic differential is its endpoint difference. -/
theorem kummerIntegral_exact (L : ℂ) (f : ℂ[T;T⁻¹]) :
    (∫ t : ℝ in 0..1, kummerEval L t (laurentDifferential ℂ f) * L) =
      kummerEndpointDifference ℂ (Units.mk0 (Complex.exp L) (Complex.exp_ne_zero L)) f := by
  rw [← kummerEval_one_sub_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ kummerEval_hasDerivAt L f t)
    (((kummerEval_continuous L _).mul_const L).intervalIntegrable 0 1)

/-- Integrate the general Laurent form expressed in `dT/T`. The pulled-back coefficient
is multiplied by `L`, the pullback of `dT/T` along the chosen path. -/
theorem kummerIntegral_normalized (L : ℂ) (f : ℂ[T;T⁻¹]) :
    (∫ t : ℝ in 0..1, kummerEval L t f * L) =
      f.coeff 0 * L +
        kummerEndpointDifference ℂ (Units.mk0 (Complex.exp L) (Complex.exp_ne_zero L))
          (laurentPrimitive ℂ f) := by
  have hf : f = C (f.coeff 0) + laurentDifferential ℂ (laurentPrimitive ℂ f) := by
    rw [laurentDifferential_primitive]
    abel
  conv_lhs => enter [1, t, 1, 2]; rw [hf]
  simp only [map_add, add_mul]
  rw [intervalIntegral.integral_add, kummerIntegral_exact]
  · have hC (t : ℝ) : kummerEval L t (C (f.coeff 0)) = f.coeff 0 := by
      simp [kummerEval]
    simp [hC]
  · exact ((kummerEval_continuous L _).mul_const L).intervalIntegrable 0 1
  · exact ((kummerEval_continuous L _).mul_const L).intervalIntegrable 0 1

/-- The period pairing on the actual global Kähler-form quotient, using the chosen
path and the positive Tate loop, respectively. -/
def kummerRelativePeriod (L : ℂ) :
    KummerKaehlerH1 ℂ (Units.mk0 (Complex.exp L) (Complex.exp_ne_zero L)) →ₗ[ℂ] ℂ × ℂ :=
  let a := Units.mk0 (Complex.exp L) (Complex.exp_ne_zero L)
  (((LinearMap.fst ℂ ℂ ℂ).smulRight L - LinearMap.snd ℂ ℂ ℂ).prod
    ((LinearMap.fst ℂ ℂ ℂ).smulRight theta)).comp (kummerKaehlerH1Equiv ℂ a).toLinearMap

/-- On a form representative the two coordinates are the integrals, subtracting the
endpoint correction on the path. Hence both values are independent of exact pairs. -/
theorem kummerRelativePeriod_mk (L : ℂ) (ω : Ω[ℂ[T;T⁻¹]⁄ℂ]) (e : ℂ) :
    kummerRelativePeriod L (Submodule.Quotient.mk (ω, e)) =
      ((∫ t : ℝ in 0..1, kummerEval L t (laurentDlogCoord ℂ ω) * L) - e,
        ∫ t : ℝ in 0..1, kummerEval theta t (laurentDlogCoord ℂ ω) * theta) := by
  rw [kummerIntegral_normalized, kummerIntegral_normalized]
  unfold kummerRelativePeriod
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, kummerKaehlerH1Equiv_mk]
  have harg : Units.mk0 (Complex.exp theta) (Complex.exp_ne_zero theta) = (1 : ℂˣ) := by
    apply Units.ext
    exact Complex.exp_two_pi_mul_I
  rw [harg]
  let c := (laurentDlogCoord ℂ ω).coeff 0
  let d := kummerEndpointDifference ℂ (Units.mk0 (Complex.exp L) (Complex.exp_ne_zero L))
    (laurentPrimitive ℂ (laurentDlogCoord ℂ ω))
  change (c * L - (e - d), c * theta) =
    (c * L + d - e, c * theta + kummerEndpointDifference ℂ 1
      (laurentPrimitive ℂ (laurentDlogCoord ℂ ω)))
  have hzero (f : ℂ[T;T⁻¹]) : kummerEndpointDifference ℂ 1 f = 0 := by
    change eval₂ (RingHom.id ℂ) 1 f - eval₂ (RingHom.id ℂ) 1 f = 0
    exact sub_self _
  rw [hzero, add_zero]
  congr 1
  ring

/-- The row corresponding to `dT/T` is given by the chosen logarithm and `2πi`. -/
theorem kummerRelativePeriod_dlog (L : ℂ) :
    kummerRelativePeriod L (Submodule.Quotient.mk (laurentDlog ℂ, 0)) = (L, theta) := by
  unfold kummerRelativePeriod
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, kummerKaehlerH1Equiv_mk, laurentDlogCoord_dlog]
  change (((1 : ℂ[T;T⁻¹]).coeff 0) * L -
    (0 - kummerEndpointDifference ℂ (Units.mk0 (Complex.exp L) (Complex.exp_ne_zero L))
      (laurentPrimitive ℂ 1)), ((1 : ℂ[T;T⁻¹]).coeff 0) * theta) = (L, theta)
  have h1 : (1 : ℂ[T;T⁻¹]) = C 1 := (map_one C).symm
  have hc : (1 : ℂ[T;T⁻¹]).coeff 0 = 1 := by rw [h1]; simp
  have hp : laurentPrimitive ℂ 1 = 0 := h1 ▸ laurentPrimitive_C ℂ 1
  rw [hc, hp, (kummerEndpointDifference ℂ _).map_zero]
  simp

/-- The endpoint form, with our minus sign for the cone differential, measures the
path with multiplicity one and vanishes on the loop. -/
theorem kummerRelativePeriod_endpoint (L : ℂ) :
    kummerRelativePeriod L (Submodule.Quotient.mk (0, -1)) = (1, 0) := by
  unfold kummerRelativePeriod
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, kummerKaehlerH1Equiv_mk]
  simp

/-- Nondegeneracy of the calculated period pairing, without assuming the
algebraic independence of any of its entries. -/
theorem kummerRelativePeriod_bijective (L : ℂ) : Function.Bijective (kummerRelativePeriod L) := by
  let a := Units.mk0 (Complex.exp L) (Complex.exp_ne_zero L)
  let e := kummerKaehlerH1Equiv ℂ a
  let M : ℂ × ℂ → ℂ × ℂ := fun v ↦ (v.1 * L - v.2, v.1 * theta)
  let N : ℂ × ℂ → ℂ × ℂ := fun v ↦ (v.2 / theta, (v.2 / theta) * L - v.1)
  have hleft : Function.LeftInverse N M := by
    rintro ⟨x, y⟩
    dsimp [N, M]
    rw [mul_div_cancel_right₀ _ theta_ne_zero]
    exact Prod.ext rfl (by ring)
  have hright : Function.RightInverse N M := by
    rintro ⟨x, y⟩
    dsimp [N, M]
    rw [div_mul_cancel₀ _ theta_ne_zero]
    exact Prod.ext (by ring) rfl
  change Function.Bijective (M ∘ e)
  exact ⟨hleft.injective.comp e.injective, hright.surjective.comp e.surjective⟩

end Bertrand325
