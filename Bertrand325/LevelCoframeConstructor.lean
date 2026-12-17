module

public import Bertrand325.LevelTopCohomology
public import Bertrand325.LevelEllipticCoframeChart
public import Bertrand325.CalibratedLevelChart

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Matrix Module PeriodPair UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open PeriodBounds MarkedSystems GeometricFamilies
open scoped Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {n : ℕ}
variable [Geo.Mixed] [Cell.HBFinite] [Cell.Frames.Existence] [Cell.Frames.PeriodBC]
variable (I : E) (hI : I ^ 2 = -1) (τ : Fin n → ℍ)
variable [IsNoetherianRing (ellipticLevelHall E I hI τ).A]

local notation "H" => ellipticLevelHall E I hI τ
local notation "a" i => ellipticLevelCoefficient I i 0
local notation "b" i => ellipticLevelCoefficient I i 1
local notation "h2" => ellipticLevelBase_two_isUnit E
local notation "hD" i => ellipticLevelCoefficient_discriminant_isUnit I hI i
local notation "d" i =>
  @weierstrassRelativeBasis (Hall.A H) (Hall.ring H)
    (@MarkedSystems.instIsDomainA H) (ellipticLevelHall_charZero I hI τ)
    (Hall.rat H) (a i) (b i) h2 (hD i)

local notation "dF" i =>
  (@levelEllipticDeRhamBasis (Fin n) _ E _ I hI τ (a i) (b i) h2 (hD i))

private theorem levelEllipticPeriodGauge_for_basis (i : Fin n) :
    Nonempty (LevelEllipticPeriodGauge I hI τ i (d i)) :=
  levelEllipticPeriodGauge_exists I hI τ i (d i) (everyLevelEllipticCalibration I hI τ i)

/-- The actual top cohomologies of the affine level cubics have a common
holomorphic chart with the specified ordered lattice at the anchor. -/
theorem levelEllipticCoframeChart_exists :
    Nonempty (LevelEllipticCoframeChart I hI τ) := by
  let U := (levelLatticeLift_exists I hI τ).some
  let G (i : Fin n) := (levelEllipticPeriodGauge_for_basis I hI τ i).some
  let T (i : Fin n) : TopCohomologyFrame H (Fin 2) :=
    LevelEllipticPeriodGauge.topCohomologyFrame (ω := dF i) (G := G i)
  have hPeriod (x : U.domain) (i : Fin n) :
      (T i).data.comparison (U.mark x) =
        glDual (movingEllipticComparisonExtension (U.parameters x.1 i)) := by
    change (G i).comparison (U.mark x) = _
    exact U.comparison_local i (G i) x
  have hHodge (i : Fin n) : (T i).data.fiber (H).zero = (ellipticComputedMHS (τ i)).dual := by
    obtain ⟨r, hr⟩ := levelElliptic_normalizedBasis_at_anchor I hI τ i
    exact levelEllipticTopCohomology_anchor_hodge I hI τ i (G i) r hr
  exact ⟨{
    frame := T
    domain := U.domain
    open_domain := U.open_domain
    anchor_mem := U.anchor_mem
    mark := U.mark
    continuous_mark := U.mark.continuous
    mark_anchor := U.mark_anchor
    base := U.base
    periodParameters := U.parameters
    period_domain := U.parameters_domain
    anchor_period := U.parameters_anchor
    analytic_period := U.comparison_matrix_analytic
    coefficients := U.level_coefficients
    periods := hPeriod
    anchor_hodge := hHodge
  }⟩

end Bertrand325
