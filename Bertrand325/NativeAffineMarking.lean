module

public import Bertrand325.NativeAffinePeriods
public import Bertrand325.NativeFittingGauge

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Filter Matrix MatrixGroups Module PeriodPair Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence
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

/-- Native periods over the genuinely flat integral marking. -/
structure NativeAffineMarkedPeriods (ω : Fin 2 → (X).HN 1) where
  marking : Marking H (Fin 2) X 1
  period : H.Mark → GL (Fin 2) ℂ
  fits (s : H.Mark) : FitsPeriod (L s) (marking.b s) ω (period s)
  integral (s : H.Mark) : (X).IntegralBasis (L s) 1 (marking.b s)
  continuous_period : Continuous (fun s => (period s).val)
  periodColumn (s : H.Mark) : ∃ (τ : ℍ) (w : ℂ), (D).Pattern (L s) τ w ∧
    ∃ G : GL (Fin 2) ℤ, G.val.map (algebraMap ℤ ℂ) *ᵥ ![w*(τ:ℂ),w] = (period s).val.col 0

private theorem NativeAffineCalibration.firstCol (ω : Fin 2 → (X).HN 1)
    {s : (Sp H.A).pt ℂ} {τ : ℍ} {w : ℂ} {h : (D).Pattern s τ w}
    (r : NativeAffineCalibration ω s τ w h) : r.Q.val.col 0 = ![w*(τ:ℂ),w] := by
  rw [r.values]
  ext i
  fin_cases i
  · rfl
  · change w * 1 = w
    exact mul_one w

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed actual calibration at one mark extends to a native
integral marking. The fitted periods and anchor table are preserved. -/
theorem nativeAffineMarkedPeriods_exists [SimplyConnectedSpace H.Mark] [LocallyPathConnectedSpace H.Mark]
    (ω : Fin 2 → (X).HN 1) (hX : (X).Stiff (SFT.anOver (Sp H.A)) (.id _))
    (calibrate : ∀ s τ w (h : (D).Pattern s τ w), Nonempty (NativeAffineCalibration ω s τ w h))
    (s₀ : H.Mark) (τ₀ : ℍ) (w₀ : ℂ) (h₀ : (D).Pattern (L s₀) τ₀ w₀)
    (r₀ : NativeAffineCalibration ω (L s₀) τ₀ w₀ h₀) :
    ∃ A : NativeAffineMarkedPeriods (h6 := h6) ω,
      A.marking.b s₀ = r₀.frame.basis ∧ A.period s₀ = r₀.Q := by
  obtain ⟨m,hm,_⟩ := geometricMarking_through hX s₀ r₀.frame.basis
  have hInt : ∀ t, (X).IntegralBasis (L t) 1 (m.b t) :=
    geometricMarking_integralSpan hX m s₀ (hm ▸ r₀.frame.integralSpan h₀)
  have hpat (t : H.Mark) : ∃ (τ : ℍ) (w : ℂ) (h : (D).Pattern (L t) τ w),
      Nonempty (NativeAffineCalibration ω (L t) τ w h) := by
    obtain ⟨τ,w,h⟩ := exists_scale_std ((D).pair (L t))
    exact ⟨τ,w,h,calibrate (L t) τ w h⟩
  choose τ w h R using hpat
  let r t := (R t).some
  have hf (t : H.Mark) := fittedGauge_exists (m.b t) (r t).frame.basis ω (r t).Q (r t).fits
    ((hInt t).trans ((r t).frame.integralSpan (h t)).symm)
  choose G hG using hf
  let P (t : H.Mark) := GeneralLinearGroup.map (algebraMap ℤ ℂ) (G t) * (r t).Q
  have hP (t : H.Mark) : FitsPeriod (L t) (m.b t) ω (P t) := hG t
  have hCont := nativeAffinePeriods_continuous ω hX m P hP hInt calibrate
  have hCol (t : H.Mark) : ∃ (τ : ℍ) (w : ℂ), (D).Pattern (L t) τ w ∧
      ∃ G : GL (Fin 2) ℤ, G.val.map (algebraMap ℤ ℂ) *ᵥ ![w*(τ:ℂ),w] = (P t).val.col 0 := by
    refine ⟨τ t,w t,h t,G t,?_⟩
    change (G t).val.map (algebraMap ℤ ℂ) *ᵥ _ =
      ((G t).val.map (algebraMap ℤ ℂ) * (r t).Q.val).col 0
    rw [Matrix.col_mul_eq_mulVec_col,(r t).firstCol ω]
  refine ⟨⟨m,P,hP,hInt,hCont,hCol⟩,hm,?_⟩
  exact fittedGauge_unique (m.b s₀) ω (P s₀) r₀.Q (hP s₀) (hm ▸ r₀.fits)

end Bertrand325
