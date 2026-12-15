module

public import Bertrand325.NativeAffinePeriods
public import Bertrand325.EllipticBettiOrder
public import Bertrand325.QuasiOrdering
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Filter Matrix MatrixGroups Module PeriodPair Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open scoped AlgebraicGeometry unitInterval Matrix

variable {H : Hall} [IsNoetherianRing H.A] [Cell.HBFinite]
variable {a d : H.A} {h2 : IsUnit (2 : H.A)} {h6 : IsUnit (6 : H.A)}
variable {hD : IsUnit (4*a^3+27*d^2)}

local notation "L" => H.seat.comp H.loc
local notation "X" => Cell.single (weierstrassAffineSFT a d h2 hD)
local notation "D" => weierstrassCubicModel a d h6 hD

set_option backward.isDefEq.respectTransparency false in
/-- Starting in the calibrated basis at the anchor fixes the same
period gauge throughout the connected analytic chart. -/
theorem nativeAffinePeriods_eq_calibration_on_pattern
    (ω : Fin 2 → (X).HN 1) (hX : (X).Stiff (SFT.anOver (Sp H.A)) (.id _))
    (m : Marking H (Fin 2) X 1) (P : H.Mark → GL (Fin 2) ℂ)
    (hP : ∀ s, FitsPeriod (L s) (m.b s) ω (P s))
    (hInt : ∀ s, (X).IntegralBasis (L s) 1 (m.b s))
    {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (f : C(T,H.Mark)) (τ : C(T,ℍ)) (w : C(T,ℂ)) (t₀ : T)
    (h : ∀ t, (D).Pattern (L (f t)) (τ t) (w t))
    (r : ∀ t, NativeAffineCalibration ω (L (f t)) (τ t) (w t) (h t))
    (h₀ : m.b (f t₀) = (r t₀).frame.basis) (t : T) :
    P (f t) = (r t).Q := by
  have hc (p : C(I,T)) (j : Fin 2) : ∃ z,
      ∀ u, (X).evB ℚ 1 ((L).comp (f.comp p)) u rfl z = (r (p u)).frame.basis j :=
    relativeAffineLoopFrame_flat a d h2 h6 hD ((L).comp (f.comp p)) (τ.comp p) (w.comp p)
      (fun u => h (p u)) (fun u => (r (p u)).frame) 0 j
  have hI (v : T) : Submodule.span ℤ (Set.range (m.b (f v))) =
      Submodule.span ℤ (Set.range (r v).frame.basis) :=
    (hInt (f v)).trans ((r v).frame.integralSpan (h v)).symm
  have he := nativePeriods_equal_constantGauge_of_flatProbe hX m ω P hP f
    (fun v => (r v).frame.basis) hc (fun v => (r v).Q) (fun v => (r v).fits) hI t₀ t
  have hSelf : (m.b (f t₀)).toMatrix (r t₀).frame.basis = 1 := by
    rw [h₀]
    exact Basis.toMatrix_self _
  apply Units.ext
  have hMap : (1 : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℂ) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [hSelf,hMap,one_mul] at he
  exact he

/-- Reordering to `(w,wτ)` identifies the actual cohomological comparison
unit with the analytic inverse-transpose comparison formula. -/
theorem nativePeriod_swap_comparison {τ : ℍ} {w : ℂ} (hw : w ≠ 0) (P : GL (Fin 2) ℂ)
    (hp : P.val = (quasiTable (scalePair (stdPair τ) w hw) (movingQuasiPeriods τ w))ᵀ) :
    (ellipticBettiSwapGL ℂ * P)⁻¹ = glDual (movingEllipticComparisonGL w hw τ) := by
  apply inv_injective
  rw [inv_inv]
  apply Units.ext
  rw [glDual_inv_val, movingQuasiTable_columns]
  ext j k
  rw [ellipticBettiSwapGL_mul_apply,hp]
  fin_cases j <;> fin_cases k <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison on an anchored local chart is its analytic formula
in the standard `(w,wτ)` order, using the native flat marking. -/
theorem nativeAffinePeriods_analyticChart
    (ω : Fin 2 → (X).HN 1) (hX : (X).Stiff (SFT.anOver (Sp H.A)) (.id _))
    (m : Marking H (Fin 2) X 1) (P : H.Mark → GL (Fin 2) ℂ)
    (hP : ∀ s, FitsPeriod (L s) (m.b s) ω (P s))
    (hInt : ∀ s, (X).IntegralBasis (L s) 1 (m.b s))
    (calibrate : ∀ s τ w (h : (D).Pattern s τ w), Nonempty (NativeAffineCalibration ω s τ w h))
    {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (f : C(T,H.Mark)) (τ : C(T,ℍ)) (w : C(T,ℂ)) (t₀ : T)
    (h : ∀ t, (D).Pattern (L (f t)) (τ t) (w t))
    (r₀ : NativeAffineCalibration ω (L (f t₀)) (τ t₀) (w t₀) (h t₀))
    (h₀ : m.b (f t₀) = r₀.frame.basis) (t : T) :
    (ellipticBettiSwapGL ℂ * P (f t))⁻¹ =
      glDual (movingEllipticComparisonGL (w t) (h t).ne (τ t)) := by
  classical
  let r (t : T) : NativeAffineCalibration ω (L (f t)) (τ t) (w t) (h t) :=
    if e : t = t₀ then e.symm ▸ r₀ else (calibrate (L (f t)) (τ t) (w t) (h t)).some
  have er : r t₀ = r₀ := by simp [r]
  have e₀ : m.b (f t₀) = (r t₀).frame.basis := er.symm ▸ h₀
  have ep := nativeAffinePeriods_eq_calibration_on_pattern ω hX m P hP hInt f τ w t₀ h r e₀ t
  exact nativePeriod_swap_comparison (h t).ne (P (f t)) (congrArg Units.val ep |>.trans (r t).values)

end Bertrand325
