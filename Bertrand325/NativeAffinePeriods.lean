module

public import Bertrand325.RelativeAffineLoopFrame
public import Bertrand325.NativePeriodContinuity
public import Bertrand325.WeierstrassLocalContinuousPattern
public import Bertrand325.WeierstrassMovingQuasi
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Filter Matrix Module PeriodPair Topology UpperHalfPlane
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

/-- The relative period unit in the calibrated integral Betti basis for
one chosen oriented lattice presentation of a genuine complex fiber. -/
structure NativeAffineCalibration (ω : Fin 2 → (X).HN 1) (s : (Sp H.A).pt ℂ)
    (τ : ℍ) (w : ℂ) (h : (D).Pattern s τ w) where
  frame : RelativeAffineLoopFrame a d h2 h6 hD s τ w
  Q : GL (Fin 2) ℂ
  fits : FitsPeriod s frame.basis ω Q
  values : Q.val = (quasiTable (scalePair (stdPair τ) w h.ne) (movingQuasiPeriods τ w))ᵀ

set_option backward.isDefEq.respectTransparency false in
/-- Each open set carrying one continuous oriented pattern has continuous
native period matrices in the actual flat marking. -/
theorem nativeAffinePeriods_continuous_on_pattern
    (ω : Fin 2 → (X).HN 1) (hX : (X).Stiff (SFT.anOver (Sp H.A)) (.id _))
    (m : Marking H (Fin 2) X 1) (P : H.Mark → GL (Fin 2) ℂ)
    (hP : ∀ s, FitsPeriod (L s) (m.b s) ω (P s))
    (hInt : ∀ s, (X).IntegralBasis (L s) 1 (m.b s))
    {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (f : C(T,H.Mark)) (τ : C(T,ℍ)) (w : C(T,ℂ)) (t₀ : T)
    (h : ∀ t, (D).Pattern (L (f t)) (τ t) (w t))
    (r : ∀ t, NativeAffineCalibration ω (L (f t)) (τ t) (w t) (h t)) :
    Continuous (fun t => (P (f t)).val) := by
  apply nativePeriods_continuous_of_flatProbe hX m ω P hP f (fun t => (r t).frame.basis)
    ?_ (fun t => (r t).Q) (fun t => (r t).fits) ?_ t₀ ?_
  · intro p j
    let b : C(I, (Sp H.A).pt ℂ) := (L).comp (f.comp p)
    exact relativeAffineLoopFrame_flat a d h2 h6 hD b (τ.comp p) (w.comp p)
      (fun t => h (p t)) (fun t => (r (p t)).frame) 0 j
  · intro t
    exact (hInt (f t)).trans ((r t).frame.integralSpan (h t)).symm
  · convert (continuous_movingQuasiTable τ w (fun t => (h t).ne)).matrix_transpose using 1
    exact funext (fun t => (r t).values)

set_option backward.isDefEq.respectTransparency false in
/-- Periods in the native marking are continuous on the genuine marked
space. This uses only the local calibration and actual pathwise cycles. -/
theorem nativeAffinePeriods_continuous [LocallyPathConnectedSpace H.Mark]
    (ω : Fin 2 → (X).HN 1) (hX : (X).Stiff (SFT.anOver (Sp H.A)) (.id _))
    (m : Marking H (Fin 2) X 1) (P : H.Mark → GL (Fin 2) ℂ)
    (hP : ∀ s, FitsPeriod (L s) (m.b s) ω (P s))
    (hInt : ∀ s, (X).IntegralBasis (L s) 1 (m.b s))
    (calibrate : ∀ s τ w (h : (D).Pattern s τ w), Nonempty (NativeAffineCalibration ω s τ w h)) :
    Continuous (fun s => (P s).val) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨τ,w,h⟩ := exists_scale_std ((D).pair (L s))
  obtain ⟨U,hU,hs,τ',w',_,_,h'⟩ := cubicPattern_exists_locally_continuous D L s h
  obtain ⟨V,⟨hV,hsV,hpc⟩,hVU⟩ := (isOpen_isPathConnected_basis s).mem_iff.mp (hU.mem_nhds hs)
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp hpc
  let f : C(V,H.Mark) := ⟨Subtype.val,continuous_subtype_val⟩
  let g : C(V,U) := ⟨fun v => ⟨v.val,hVU v.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have h'' (v : V) : (D).Pattern (L (f v)) (τ'.comp g v) (w'.comp g v) := h' (g v)
  apply ContinuousOn.continuousAt _ (hV.mem_nhds hsV)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact nativeAffinePeriods_continuous_on_pattern ω hX m P hP hInt f (τ'.comp g) (w'.comp g)
    ⟨s,hsV⟩ h'' (fun v => (calibrate (L (f v)) _ _ (h'' v)).some)

end Bertrand325
