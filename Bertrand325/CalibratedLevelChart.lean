module

public import Bertrand325.LevelEllipticCalibration
public import Bertrand325.LevelEllipticPeriodGauge
public import Bertrand325.LevelLatticeLift
public import Bertrand325.MovingPatternFromCoefficients

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Matrix Module PeriodPair UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open PeriodBounds MarkedSystems GeometricFamilies
open scoped Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {n : ℕ}
variable [Geo.Comparison] [Cell.Frames.Existence] [Cell.Frames.PeriodBC]
variable {I : E} {hI : I ^ 2 = -1} {τ : Fin n → ℍ}
variable [IsNoetherianRing (ellipticLevelHall E I hI τ).A]

namespace LevelLatticeLift

local notation "H" => ellipticLevelHall E I hI τ
local notation "a" i => ellipticLevelCoefficient I i 0
local notation "b" i => ellipticLevelCoefficient I i 1
local notation "h2" => ellipticLevelBase_two_isUnit E
local notation "h6" => ellipticLevelBase_six_isUnit (E := E) (κ := Fin n)
local notation "hD" i => ellipticLevelCoefficient_discriminant_isUnit I hI i
local notation "d" i =>
  @weierstrassRelativeBasis (Hall.A H) (Hall.ring H)
    (@MarkedSystems.instIsDomainA H) (ellipticLevelHall_charZero I hI τ)
    (Hall.rat H) (a i) (b i) h2 (hD i)
local notation "L" => ContinuousMap.comp (Hall.seat H) (Hall.loc H)

variable (U : LevelLatticeLift I hI τ)

local notation "p₀" => ellipticLevelLatticeAnchor I hI τ

def anchor : U.domain := ⟨p₀.1, U.anchor_mem⟩

def scale (i : Fin n) : C(U.domain, ℂ) :=
  ⟨fun x => (U.parameters x.1 i).1, Continuous.fst
    ((continuousOn_iff_continuous_restrict.mp fun x hx => (U.parameters_analytic ⟨x, hx⟩ i).continuousAt.continuousWithinAt))⟩

def ratio (i : Fin n) : C(U.domain, ℍ) :=
  ⟨fun x => ⟨(U.parameters x.1 i).2, (U.parameters_domain x i).2⟩,
    Continuous.upperHalfPlaneMk (Continuous.snd
      ((continuousOn_iff_continuous_restrict.mp fun x hx => (U.parameters_analytic ⟨x, hx⟩ i).continuousAt.continuousWithinAt))) _⟩

theorem level_coefficients (x : U.domain) (i : Fin n) :
    let P := markedPeriodPair ⟨U.parameters x.1 i, U.parameters_domain x i⟩
    let f := (H).loc (U.mark x)
    f (a i) = -P.g₂ / 4 ∧ f (b i) = -P.g₃ / 4 := by
  apply levelPoint_coefficients_of_markedParameters I hI τ
  rw [U.base x]
  exact U.invariants x i

theorem pattern (i : Fin n) (x : U.domain) :
    (ellipticLevelCubic I hI i).Pattern (L (U.mark x)) (U.ratio i x) (U.scale i x) := by
  let f := ((H).loc (U.mark x)).toRingHom
  have ht : ofComplex (U.parameters x.1 i).2 = U.ratio i x :=
    ofComplex_apply_of_im_pos (U.parameters_domain x i).2
  have h := U.level_coefficients x i
  simp only [markedPeriodPair, ht] at h
  have hp := cubicPattern_of_scaledCoefficients (ellipticLevelCubic I hI i) (a i) (b i)
    rfl rfl f (U.ratio i x) (U.scale i x) (U.parameters_domain x i).1 h.1 h.2
  exact hp

set_option maxHeartbeats 650000 in
theorem comparison_local (i : Fin n) (G : LevelEllipticPeriodGauge I hI τ i (d i))
    (x : U.domain) :
    G.comparison (U.mark x) =
      glDual (movingEllipticComparisonExtension (U.parameters x.1 i)) := by
  letI : PathConnectedSpace U.domain :=
    isPathConnected_iff_pathConnectedSpace.mp U.pathConnected_domain
  have hz : U.ratio i U.anchor = τ i :=
    UpperHalfPlane.coe_injective (congrArg Prod.snd (U.parameters_anchor i))
  have hw : U.scale i U.anchor = 1 := congrArg Prod.fst (U.parameters_anchor i)
  have hpat := ellipticLevelHall_anchor_pattern I hI τ i (ellipticLevelCubic I hI i) rfl rfl
  have h := nativeAffinePeriods_analyticChart_from_anchor («H» := H)
    («a» := a i) («d» := b i) («h2» := h2) («h6» := h6) («hD» := hD i) (d i)
    (weierstrassAffine_stiff (a i) (b i) h2 (hD i))
    G.native.marking G.native.period G.native.fits G.native.integral (everyLevelEllipticCalibration I hI τ i)
    U.mark (U.ratio i) (U.scale i) U.anchor (U.pattern i)
    (H).zero (τ i) 1 hpat G.anchor G.anchor_basis U.mark_anchor hz hw x
  change (ellipticBettiSwapGL ℂ * G.native.period (U.mark x))⁻¹ = _
  rw [h, movingEllipticComparisonExtension, dif_pos (U.parameters_domain x i)]
  have ht : ofComplex (U.parameters x.1 i).2 = U.ratio i x :=
    ofComplex_apply_of_im_pos (U.parameters_domain x i).2
  rw [ht]
  rfl

theorem comparison_matrix_analytic (x : U.domain) (i : Fin n) :
    AnalyticAt ℂ (fun y j k => (movingEllipticComparisonExtension (U.parameters y i)).val j k) x.1 := by
  apply (U.matrix_analytic x i).congr
  filter_upwards [U.open_domain.mem_nhds x.2] with y hy
  have hp := U.parameters_domain ⟨y, hy⟩ i
  simpa only [movingEllipticComparisonExtension, dif_pos hp] using markedPeriodMatrix_eq ⟨_, hp⟩

end LevelLatticeLift

end Bertrand325
