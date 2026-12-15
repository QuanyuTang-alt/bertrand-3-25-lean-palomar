module

public import Bertrand325.LevelEllipticPeriodGauge
public import Bertrand325.TopCohomologyFrame
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandFiberMHS

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Bertrand325

open AlgebraicGeometry Matrix MatrixGroups Module UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

variable {κ : Type} [Fintype κ] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ) (i : κ)
variable [IsNoetherianRing (ellipticLevelHall E I hI τ).A] [Cell.HBFinite]

local notation "H" => ellipticLevelHall E I hI τ
local notation "L" => ContinuousMap.comp (Hall.seat H) (Hall.loc H)
local notation "a" => ellipticLevelCoefficient I i 0
local notation "b" => ellipticLevelCoefficient I i 1
local notation "h2" => ellipticLevelBase_two_isUnit E
local notation "hD" => ellipticLevelCoefficient_discriminant_isUnit I hI i
local notation "X" => Cell.single (weierstrassAffineSFT a b h2 hD)

variable {I hI τ i} [Geo.Mixed]
section Hodge

variable {ω : Fin 2 → (Cell.single (weierstrassAffineSFT
  (ellipticLevelCoefficient I i 0) (ellipticLevelCoefficient I i 1)
  (ellipticLevelBase_two_isUnit E) (ellipticLevelCoefficient_discriminant_isUnit I hI i))).HN 1}
variable (G : LevelEllipticPeriodGauge I hI τ i ω)

theorem LevelEllipticPeriodGauge.hodge_existsUnique (p : (H).Mark) :
    ∃! F : MHS (Fin 2), FitsMHS (L p) (G.marking.b p) F := by
  change ∃! F : MHS (Fin 2), FitsMHS (Sp.pt ((H).loc p).toRingHom) (G.marking.b p) F
  exact existsUnique_actual_fitsMHS (G.marking.b p)

/-- The unique geometric Hodge structure at the chosen mark. -/
def LevelEllipticPeriodGauge.actualHodge (p : (H).Mark) : MHS (Fin 2) :=
  Classical.choose (hodge_existsUnique (G := G) p).exists

theorem LevelEllipticPeriodGauge.actualHodge_fits (p : (H).Mark) :
    FitsMHS (L p) (G.marking.b p) (actualHodge (G := G) p) :=
  Classical.choose_spec (hodge_existsUnique (G := G) p).exists

end Hodge

variable {ω : Basis (Fin 2) (EllipticLevelBase E κ)
  ((Cell.single (weierstrassAffineSFT
  (ellipticLevelCoefficient I i 0) (ellipticLevelCoefficient I i 1)
  (ellipticLevelBase_two_isUnit E) (ellipticLevelCoefficient_discriminant_isUnit I hI i))).HN 1)}
variable (G : LevelEllipticPeriodGauge I hI τ i (fun j => ω j))

/-- The actual geometric top degree frame, using the unique geometric
Hodge structure at each mark. -/
def LevelEllipticPeriodGauge.topCohomologyFrame : TopCohomologyFrame H (Fin 2) where
  compactification := (levelWeierstrassCompactification E I hI τ i).toSnPair
  degree := 1
  affine := by
    change IsAffineHom (Sp.map (algebraMap (EllipticLevelBase E κ) (EllipticAffineRing a b)))
    infer_instance
  dim := weierstrassAffine_rdim a b h2 hD
  marking := G.marking
  deRham := ω
  data := ⟨G.comparison, actualHodge (G := G)⟩
  periods := G.fits
  hodge := actualHodge_fits (G := G)
  integral := G.integral
  level := G.level

/-- Any computed Hodge data that fits this actual geometric marking is
its fiber in the top-cohomology frame. -/
theorem LevelEllipticPeriodGauge.topCohomologyFrame_hodge_eq
    (p : (H).Mark) (F : MHS (Fin 2)) (hF : FitsMHS (L p) (G.marking.b p) F) :
    (topCohomologyFrame (ω := ω) (G := G)).data.fiber p = F := by
  change actualHodge (G := G) p = F
  exact (hodge_existsUnique (G := G) p).unique (actualHodge_fits (G := G) p) hF

end Bertrand325
