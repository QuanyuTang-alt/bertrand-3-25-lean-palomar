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
local notation "d" => weierstrassRelativeBasis (R := EllipticLevelBase E κ) a b h2 hD
local notation "L" => ContinuousMap.comp (Hall.seat H) (Hall.loc H)

variable (G : LevelEllipticPeriodGauge I hI τ i (fun j =>
  weierstrassRelativeBasis (R := EllipticLevelBase E κ)
    (ellipticLevelCoefficient I i 0) (ellipticLevelCoefficient I i 1)
    (ellipticLevelBase_two_isUnit E) (ellipticLevelCoefficient_discriminant_isUnit I hI i) j))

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
    (r : Basis (Fin 2) ℂ ((AffineWeierstrassCell s₀).HD 1))
    (hr : IsAffineNormalizedBasis s₀ r) :
    (G.topCohomologyFrame (ω := d)).data.fiber (H).zero =
      (ellipticComputedMHS (τ i)).dual := by
  have e : (Sp.map f₀).pt (Sp.pt (RingHom.id ℂ)) = L (H).zero := by
    change (Sp.map f₀).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt f₀
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  let u : Cell.Along (AffineWeierstrassCell s₀) X (Sp.map f₀) :=
    Cell.Along.singleCart (weierstrassCalibrationCart a b f₀ h2 hD)
  have hU : u.IsCart := Cell.Along.isCart_singleCart (weierstrassCalibrationCart a b f₀ h2 hD)
  have hCol : ((G.comparison (H).zero)⁻¹).val *ᵥ (Pi.single 0 1) =
      (1 : ℂ) • (![1, (τ i : ℂ)] : Fin 2 → ℂ) := by
    rw [G.comparison_anchor, glDual_inv_val, Matrix.mulVec_single_one,
      movingEllipticComparisonGL_entries, one_smul]
    funext j
    fin_cases j <;> simp [Matrix.col_apply, scaledPeriodPair]
  have hAnchor : FitsMHS (L (H).zero) (G.marking.b (H).zero) (ellipticComputedMHS (τ i)).dual :=
    fitsMHS_of_fittedAffinePeriod (k := ℂ) (s := s₀) (σ := RingHom.id ℂ) (u := u)
      hU e (G.marking.b (H).zero) d r hr
      (weierstrassCalibrationCart_specialization a b f₀ h2 hD hr)
      (G.comparison (H).zero)⁻¹ (G.fits (H).zero) (τ i) one_ne_zero hCol
  exact G.topCohomologyFrame_hodge_eq (ω := d) (H).zero _ hAnchor

end Bertrand325
