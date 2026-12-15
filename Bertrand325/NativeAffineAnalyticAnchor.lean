module

public import Bertrand325.NativeAffineAnalyticChart

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Matrix PeriodPair Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open scoped AlgebraicGeometry Matrix

variable {H : Hall} [IsNoetherianRing H.A] [Cell.HBFinite]
variable {a d : H.A} {h2 : IsUnit (2 : H.A)} {h6 : IsUnit (6 : H.A)}
variable {hD : IsUnit (4*a^3+27*d^2)}

local notation "L" => H.seat.comp H.loc
local notation "X" => Cell.single (weierstrassAffineSFT a d h2 hD)
local notation "D" => weierstrassCubicModel a d h6 hD

/-- The chart anchor may be presented by its given mark and parameters. -/
theorem nativeAffinePeriods_analyticChart_from_anchor
    (ω : Fin 2 → (X).HN 1) (hX : (X).Stiff (SFT.anOver (Sp H.A)) (.id _))
    (m : Marking H (Fin 2) X 1) (P : H.Mark → GL (Fin 2) ℂ)
    (hP : ∀ s, FitsPeriod (L s) (m.b s) ω (P s))
    (hInt : ∀ s, (X).IntegralBasis (L s) 1 (m.b s))
    (calibrate : ∀ s τ w (h : (D).Pattern s τ w), Nonempty (NativeAffineCalibration ω s τ w h))
    {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (f : C(T,H.Mark)) (τ : C(T,ℍ)) (w : C(T,ℂ)) (t₀ : T)
    (h : ∀ t, (D).Pattern (L (f t)) (τ t) (w t))
    (s₀ : H.Mark) (τ₀ : ℍ) (w₀ : ℂ) (h₀ : (D).Pattern (L s₀) τ₀ w₀)
    (r₀ : NativeAffineCalibration ω (L s₀) τ₀ w₀ h₀)
    (hm : m.b s₀ = r₀.frame.basis) (hf : f t₀ = s₀) (hτ : τ t₀ = τ₀) (hw : w t₀ = w₀)
    (t : T) : (ellipticBettiSwapGL ℂ * P (f t))⁻¹ =
      glDual (movingEllipticComparisonGL (w t) (h t).ne (τ t)) := by
  subst s₀
  subst τ₀
  subst w₀
  exact nativeAffinePeriods_analyticChart ω hX m P hP hInt calibrate f τ w t₀ h r₀ hm t

end Bertrand325
