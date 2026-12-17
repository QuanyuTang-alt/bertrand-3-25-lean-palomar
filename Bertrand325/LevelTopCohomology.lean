module

public import Bertrand325.AffineFittedHodge
public import Bertrand325.LevelEllipticCohomologyFrame
public import Bertrand325.LevelEllipticCalibration
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandFiberMHS

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Bertrand325

open Matrix Module AlgebraicGeometry
open scoped UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open PeriodBounds MarkedSystems GeometricFamilies

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {κ : Type} [Fintype κ]
variable [Geo.Mixed] [Cell.Frames.PeriodBC]
variable (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ) (i : κ)
variable [IsNoetherianRing (ellipticLevelHall E I hI τ).A]

local notation "H" => ellipticLevelHall E I hI τ
local notation "a" => ellipticLevelCoefficient I i 0
local notation "b" => ellipticLevelCoefficient I i 1
local notation "h2" => ellipticLevelBase_two_isUnit E
local notation "hD" => ellipticLevelCoefficient_discriminant_isUnit I hI i
local notation "X" => Cell.single (weierstrassAffineSFT a b h2 hD)
local notation "dF" =>
  (@levelEllipticDeRhamBasis κ _ E _ I hI τ a b h2 hD)
local notation "d" =>
  (@levelAffineBasisValues κ _ E _ I hI τ i dF)
local notation "L" => ContinuousMap.comp (Hall.seat H) (Hall.loc H)

/-- The evaluation at the normalized anchor of the level base. -/
@[implicit_reducible] def levelAnchorMap : EllipticLevelBase E κ →+* ℂ := by
  change (H).A →+* ℂ
  exact ((H).loc (H).zero).toRingHom

local notation "f₀" => levelAnchorMap I hI τ
local notation "s₀" =>
  weierstrassCalibrationModel (f₀ a) (f₀ b) (weierstrass_two_unit_map f₀ h2)
    (weierstrass_discriminant_unit_map f₀ hD)

set_option backward.isDefEq.respectTransparency false in
theorem levelEllipticTopCohomology_anchor_hodge
    (G : LevelEllipticPeriodGauge I hI τ i d)
    (r : Basis (Fin 2) ℂ ((AffineWeierstrassCell s₀).HD 1))
    (hr : IsAffineNormalizedBasis s₀ r) :
    (G.topCohomologyFrame (ω := dF)).data.fiber (H).zero =
      (ellipticComputedMHS (τ i)).dual := by
  have e : (Sp.map f₀).pt (Sp.pt (RingHom.id ℂ)) = L (H).zero := by
    change (Sp.map f₀).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt f₀
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  have hp : L (H).zero = Sp.pt ((RingHom.id ℂ).comp f₀) := by
    change Sp.pt f₀ = Sp.pt ((RingHom.id ℂ).comp f₀)
    rw [RingHom.id_comp]
  let u : Cell.Along (AffineWeierstrassCell s₀) X (Sp.map f₀) :=
    Cell.Along.singleCart (weierstrassCalibrationCart a b f₀ h2 hD)
  have hU : u.IsCart := Cell.Along.isCart_singleCart (weierstrassCalibrationCart a b f₀ h2 hD)
  have hCol : ((G.comparison (H).zero)⁻¹).val *ᵥ (Pi.single 0 1) =
      (1 : ℂ) • (![1, (τ i : ℂ)] : Fin 2 → ℂ) := by
    rw [G.comparison_anchor, glDual_inv_val, Matrix.mulVec_single_one,
      movingEllipticComparisonGL_entries, one_smul]
    funext j
    fin_cases j <;> simp [Matrix.col_apply, scaledPeriodPair]
  have hCoords : CalibratedDeRhamCoordinates u d r :=
    weierstrassCalibrationCart_coordinates a b f₀ h2 hD hr
  have hFit := @LevelEllipticPeriodGauge.fits κ _ E _ I hI τ i _ _ _ G (H).zero
  have hAnchor : FitsMHS (L (H).zero) (G.marking.b (H).zero) (ellipticComputedMHS (τ i)).dual :=
    fitsMHS_of_fittedAffinePeriod_at (k := ℂ) (s := s₀) (σ := RingHom.id ℂ) (u := u)
      hU (L (H).zero) hp e (G.marking.b (H).zero) d r hr hCoords
      (G.comparison (H).zero)⁻¹ (@hFit) (τ i) one_ne_zero hCol
  exact G.topCohomologyFrame_hodge_eq (ω := dF) (H).zero _ hAnchor

end Bertrand325
