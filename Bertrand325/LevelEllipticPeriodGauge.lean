module

public import Bertrand325.LevelWeierstrassFamily
public import Bertrand325.NativeAffineMarking
public import Bertrand325.NativeAffineAnalyticAnchor
public import Bertrand325.NativeEllipticLevel
public import Bertrand325.EllipticBettiOrderIntegral
public import Bertrand325.LevelHallAnchorPattern
public import Bertrand325.PolynomialOpenHallLocallyPath
public import Bertrand325.WeierstrassAffineStiffness

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Bertrand325

open AlgebraicGeometry Matrix MatrixGroups Module PeriodPair Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open scoped AlgebraicGeometry Matrix

variable {κ : Type} [Fintype κ] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ) (i : κ)
variable [IsNoetherianRing (ellipticLevelHall E I hI τ).A] [Cell.HBFinite]

local notation "H" => ellipticLevelHall E I hI τ
local notation "L" => ContinuousMap.comp (Hall.seat H) (Hall.loc H)
local notation "C" => ellipticLevelCubic I hI i
local notation "a" => ellipticLevelCoefficient I i 0
local notation "b" => ellipticLevelCoefficient I i 1
local notation "h2" => ellipticLevelBase_two_isUnit E
local notation "h6" => ellipticLevelBase_six_isUnit (E := E) (κ := κ)
local notation "hD" => ellipticLevelCoefficient_discriminant_isUnit I hI i
local notation "X" => Cell.single (weierstrassAffineSFT a b h2 hD)

/-- The actual marked level-four gauge, with the chosen nome calibration
at its anchor. -/
structure LevelEllipticPeriodGauge (ω : Fin 2 → (X).HN 1) where
  native : NativeAffineMarkedPeriods («H» := H) («a» := a) (d := b) («h2» := h2) («h6» := h6) («hD» := hD) ω
  anchor : NativeAffineCalibration («H» := H) («a» := a) (d := b) («h2» := h2) («h6» := h6) («hD» := hD) ω (L (H).zero) (τ i) 1
    (ellipticLevelHall_anchor_pattern I hI τ i C rfl rfl)
  anchor_basis : native.marking.b (H).zero = anchor.frame.basis
  anchor_period : native.period (H).zero = anchor.Q

namespace LevelEllipticPeriodGauge

variable {I hI τ i}

variable {ω : Fin 2 → (Cell.single (weierstrassAffineSFT
  (ellipticLevelCoefficient I i 0) (ellipticLevelCoefficient I i 1)
  (ellipticLevelBase_two_isUnit E) (ellipticLevelCoefficient_discriminant_isUnit I hI i))).HN 1}
variable (G : LevelEllipticPeriodGauge I hI τ i ω)

/-- The integral marking in the standard order of the two nome periods. -/
def marking : Marking H (Fin 2) X 1 := swapEllipticMarking G.native.marking

def comparison (p : (H).Mark) : GL (Fin 2) ℂ :=
  (ellipticBettiSwapGL ℂ * G.native.period p)⁻¹

theorem fits (p : (H).Mark) : FitsPeriod (L p) (G.marking.b p) ω (G.comparison p)⁻¹ := by
  rw [comparison, inv_inv]
  exact fitsPeriod_swapElliptic (G.native.marking.b p) ω (G.native.period p) (G.native.fits p)

theorem integral (p : (H).Mark) : (X).IntegralBasis (L p) 1 (G.marking.b p) :=
  swapEllipticMarking_integral G.native.marking p (G.native.integral p)

theorem comparison_anchor : G.comparison (H).zero = glDual (movingEllipticComparisonGL 1 one_ne_zero (τ i)) := by
  rw [comparison,G.anchor_period]
  exact nativePeriod_swap_comparison one_ne_zero G.anchor.Q G.anchor.values

theorem level (p q : (H).Mark) (e : (H).loc p = (H).loc q) :
    ∃ U : GL (Fin 2) ℤ, GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) U = 1 ∧
      ∀ j, Marking.remark e (G.marking.b p j) = ∑ k, (U.val k j : ℚ) • G.marking.b q k := by
  let x := (exists_ellipticLevelLatticeAnchor E I hI τ).choose
  letI : SimplyConnectedSpace (H).Mark :=
    (polynomialOpenHall_loc_properties E (ellipticLevelOpenPolynomial E κ)
      ellipticLevelOpenPolynomial_ne_zero x).2.2
  apply swapEllipticMarking_level G.native.marking p q e
  have h0 : 0 < ((G.native.period (H).zero).val 0 0 / (G.native.period (H).zero).val 1 0).im := by
    rw [G.anchor_period,G.anchor.values]
    change 0 < ((1 * (τ i : ℂ)) / (1 * 1)).im
    have ht : 0 < ((τ i : ℍ) : ℂ).im := (τ i).im_pos
    simpa only [one_mul, div_one] using ht
  exact nativeEllipticMarking_levelFour I hI i (L) (fun _ _ h => congrArg (fun x => (H).seat x) h)
    G.native.marking ω G.native.period G.native.fits G.native.integral G.native.continuous_period
    G.native.periodColumn (H).zero h0 p q e

end LevelEllipticPeriodGauge

/-- The actual affine level model and its calibrated local periods give
the global fitted period gauge. -/
theorem levelEllipticPeriodGauge_exists (ω : Fin 2 → (X).HN 1)
    (calibrate : ∀ s z v (h : (C).Pattern s z v), Nonempty (NativeAffineCalibration («H» := H) («a» := a) (d := b) («h2» := h2) («h6» := h6) («hD» := hD) ω s z v h)) :
    Nonempty (LevelEllipticPeriodGauge I hI τ i ω) := by
  let x := (exists_ellipticLevelLatticeAnchor E I hI τ).choose
  letI : SimplyConnectedSpace (H).Mark :=
    (polynomialOpenHall_loc_properties E (ellipticLevelOpenPolynomial E κ)
      ellipticLevelOpenPolynomial_ne_zero x).2.2
  letI : LocallyPathConnectedSpace (H).Mark :=
    polynomialOpenHall_locallyPathConnected E (ellipticLevelOpenPolynomial E κ)
      ellipticLevelOpenPolynomial_ne_zero x
  have h0 := ellipticLevelHall_anchor_pattern I hI τ i C rfl rfl
  let r := (calibrate (L (H).zero) (τ i) 1 h0).some
  obtain ⟨M,hM,hP⟩ := nativeAffineMarkedPeriods_exists («H» := H) ω (weierstrassAffine_stiff a b h2 hD)
    calibrate (H).zero (τ i) 1 h0 r
  exact ⟨⟨M,r,hM,hP⟩⟩

end Bertrand325
