module

public import Bertrand325.LevelEllipticPeriodGauge
public import Bertrand325.LevelEllipticCalibration
public import Bertrand325.TopCohomologyFrame
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandFiberMHS

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Bertrand325

open AlgebraicGeometry Matrix MatrixGroups Module UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

variable {κ : Type} [indexFinite : Fintype κ] {E : IntermediateField ℚ ℂ} [coeffFinite : FiniteDimensional ℚ E]
variable (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ) (i : κ)
variable [levelNoetherian : IsNoetherianRing (ellipticLevelHall E I hI τ).A] [bettiFinite : Cell.HBFinite]

local notation "H" => ellipticLevelHall E I hI τ
local notation "L" => ContinuousMap.comp (Hall.seat H) (Hall.loc H)
local notation "a" => ellipticLevelCoefficient I i 0
local notation "b" => ellipticLevelCoefficient I i 1
local notation "h2" => ellipticLevelBase_two_isUnit E
local notation "hD" => ellipticLevelCoefficient_discriminant_isUnit I hI i
local notation "X" => Cell.single (weierstrassAffineSFT a b h2 hD)

variable {I hI τ i} [levelMixed : Geo.Mixed]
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

local notation "levelOpen" => weierstrassAffineSFT (R := Hall.A H) a b h2 hD

/-- The base ring, cell, and degree specifying relative de Rham cohomology. -/
structure AffineCohomologyInput where
  R : Type
  ring : CommRing R
  cell : @Cell (@SchFT R ring) _
  degree : ℤ

def AffineCohomologyInput.coeff (x : AffineCohomologyInput) : Type :=
  @Cell.HN x.R x.ring x.cell x.degree

def AffineCohomologyInput.transport {P Q : AffineCohomologyInput} (e : P = Q)
    (p : P.coeff) : Q.coeff :=
  cast (congrArg AffineCohomologyInput.coeff e) p

def levelFrameInput : AffineCohomologyInput :=
  ⟨Hall.A H, Hall.ring H, Cell.single (C := SFT (Sp (Hall.A H))) levelOpen, Int.ofNat 1⟩

def levelGaugeInput : AffineCohomologyInput :=
  ⟨EllipticLevelBase E κ, inferInstance, X, (1 : ℤ)⟩

local notation "frameInput" => (@levelFrameInput κ indexFinite E coeffFinite I hI τ i)
local notation "gaugeInput" =>
  (@levelGaugeInput κ indexFinite E coeffFinite I hI i)

/-- The frame and the period gauge use the same affine family and degree. -/
@[reducible] def frameInput_eq_gaugeInput : frameInput = gaugeInput := rfl

def transferWeierstrassBasis {R : Type} [CommRing R] {A B : Cell (SchFT R)} {p q : ℤ}
    (e : A = B) (h : p = q) (η : Basis (Fin 2) R (A.HN p)) : Basis (Fin 2) R (B.HN q) := by
  cases e
  cases h
  exact η

/-- The de Rham basis type for the specified affine Weierstrass presentation. -/
def WeierstrassFrameBasis {R : Type} [CommRing R] (α β : R)
    (h₂ : IsUnit (2 : R)) (hΔ : IsUnit (4 * α^3 + 27 * β^2)) : Type :=
  Basis (Fin 2) R
    (Cell.HN (Cell.single (C := SFT (Sp R)) (weierstrassAffineSFT α β h₂ hΔ)) (Int.ofNat 1))

def weierstrassBasisForFrame {R : Type} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℚ R]
    (α β : R) (h₂ : IsUnit (2 : R)) (hΔ : IsUnit (4 * α^3 + 27 * β^2)) :
    WeierstrassFrameBasis α β h₂ hΔ :=
  transferWeierstrassBasis
    (A := Cell.single (C := SchFT R) (weierstrassAffineSFT α β h₂ hΔ))
    (B := Cell.single (C := SFT (Sp R)) (weierstrassAffineSFT α β h₂ hΔ))
    (p := (1 : ℤ)) (q := Int.ofNat 1) rfl rfl (weierstrassRelativeBasis α β h₂ hΔ)

/-- The relative Weierstrass basis in the coordinates of the geometric frame. -/
def levelEllipticDeRhamBasis
    (α β : Hall.A H) (h₂ : IsUnit (2 : Hall.A H)) (hΔ : IsUnit (4 * α^3 + 27 * β^2)) :
    WeierstrassFrameBasis α β h₂ hΔ :=
  @weierstrassBasisForFrame (Hall.A H) (Hall.ring H) (inferInstanceAs (IsDomain (Hall.A H)))
    (inferInstanceAs (CharZero (EllipticLevelBase E κ))) (Hall.rat H) α β h₂ hΔ

def levelAffineFrameBasis : Type :=
  @WeierstrassFrameBasis (Hall.A H) (Hall.ring H) a b h2 hD

local notation "levelBasis" => (@levelAffineFrameBasis κ indexFinite E coeffFinite I hI τ i)

set_option maxHeartbeats 4500000 in
def levelAffineBasisValues (η : levelBasis) (j : Fin 2) : (gaugeInput).coeff :=
  AffineCohomologyInput.transport frameInput_eq_gaugeInput
    ((show Basis (Fin 2) (Hall.A H)
      (Cell.HN (Cell.single (C := SFT (Sp (Hall.A H))) levelOpen) (Int.ofNat 1)) from η) j)

/-- Assemble a top cohomology frame using a specified presentation of the affine open. -/
def TopCohomologyFrame.ofAffineOpen {H₀ : Hall} {m : Type} [Fintype m] [DecidableEq m]
    (S : SNC H₀.A) (U : SFT (Sp H₀.A)) (e : S.U = U) (degree : ℕ)
    (affine : IsAffineHom U.π) (dim : ∀ z, U.π.rdim z = degree)
    (marking : Marking H₀ m (Cell.single (C := SFT (Sp H₀.A)) U) degree)
    (deRham : Basis m H₀.A ((Cell.single (C := SFT (Sp H₀.A)) U).HN degree))
    (data : CohomologyFrameData H₀ m)
    (periods : ∀ p, FitsPeriod (H₀.seat (H₀.loc p)) (marking.b p) deRham (data.comparison p)⁻¹)
    (hodge : ∀ p, FitsMHS (H₀.seat (H₀.loc p)) (marking.b p) (data.fiber p))
    (integral : ∀ p, (Cell.single (C := SFT (Sp H₀.A)) U).IntegralBasis _ degree (marking.b p))
    (level : ∀ p q (h : H₀.loc p = H₀.loc q), ∃ M : GL m ℤ,
      GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) M = 1 ∧
      ∀ j, Marking.remark h (marking.b p j) = ∑ k, (M.val k j : ℚ) • marking.b q k) :
    TopCohomologyFrame H₀ m := by
  cases e
  exact ⟨S, degree, affine, dim, marking, deRham, data, @periods, @hodge, @integral, @level⟩

set_option maxHeartbeats 4500000 in
/-- The actual geometric top degree frame, using the unique geometric
Hodge structure at each mark. -/
def LevelEllipticPeriodGauge.topCohomologyFrame
    {ω : levelBasis}
    (G : @LevelEllipticPeriodGauge κ indexFinite E coeffFinite I hI τ i
      levelNoetherian (@levelAffineBasisValues κ indexFinite E coeffFinite I hI τ i ω)) :
    TopCohomologyFrame H (Fin 2) :=
  TopCohomologyFrame.ofAffineOpen (levelWeierstrassCompactification E I hI τ i).toSnPair
    levelOpen rfl 1
    (by
      change IsAffineHom (Sp.map (algebraMap (EllipticLevelBase E κ) (EllipticAffineRing a b)))
      infer_instance)
    (weierstrassAffine_rdim a b h2 hD) G.marking ω
    ⟨G.comparison, actualHodge (G := G)⟩
    (@LevelEllipticPeriodGauge.fits κ indexFinite E coeffFinite I hI τ i
      levelNoetherian bettiFinite _ G)
    (@LevelEllipticPeriodGauge.actualHodge_fits κ indexFinite E coeffFinite I hI τ i
      levelNoetherian bettiFinite levelMixed _ G)
    (@LevelEllipticPeriodGauge.integral κ indexFinite E coeffFinite I hI τ i
      levelNoetherian bettiFinite _ G)
    (@LevelEllipticPeriodGauge.level κ indexFinite E coeffFinite I hI τ i
      levelNoetherian bettiFinite _ G)

set_option maxHeartbeats 4500000 in
/-- Any computed Hodge data that fits this actual geometric marking is
its fiber in the top-cohomology frame. -/
theorem LevelEllipticPeriodGauge.topCohomologyFrame_hodge_eq
    {ω : levelBasis}
    (G : @LevelEllipticPeriodGauge κ indexFinite E coeffFinite I hI τ i
      levelNoetherian (@levelAffineBasisValues κ indexFinite E coeffFinite I hI τ i ω))
    (p : (H).Mark) (F : MHS (Fin 2)) (hF : FitsMHS (L p) (G.marking.b p) F) :
    (topCohomologyFrame (ω := ω) (G := G)).data.fiber p = F := by
  change actualHodge (G := G) p = F
  exact (hodge_existsUnique (G := G) p).unique (actualHodge_fits (G := G) p) hF

end Bertrand325
