module

public import Bertrand325.NativeAffinePeriods
public import Bertrand325.RelativeAffineCalibration
public import Bertrand325.CalibratedFitsPeriod
public import Bertrand325.EllipticZeta

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Matrix Module PeriodPair Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open scoped AlgebraicGeometry unitInterval Matrix

variable {H : Hall} [IsNoetherianRing H.A]
variable {a d : H.A} {h2 : IsUnit (2 : H.A)} {h6 : IsUnit (6 : H.A)}
variable {hD : IsUnit (4*a^3+27*d^2)}

local notation "X" => Cell.single (weierstrassAffineSFT a d h2 hD)
local notation "D" => weierstrassCubicModel a d h6 hD

/-- Specialization of the chosen relative classes to the normalized
de Rham basis of the complex fiber. -/
def NativeAffineBasisNormalization {K : Type} [Field K]
    (ω : Fin 2 → (X).HN 1) (fEmb : H.A →+* K) : Prop :=
  let s := weierstrassCalibrationModel (fEmb a) (fEmb d) (weierstrass_two_unit_map fEmb h2)
    (weierstrass_discriminant_unit_map fEmb hD)
  let u := Cell.Along.singleCart (weierstrassCalibrationCart a d fEmb h2 hD)
  ∀ b : Basis (Fin 2) K ((Cell.single (U s)).HD 1), IsAffineNormalizedBasis s b →
    CalibratedDeRhamCoordinates u ω b

set_option backward.isDefEq.respectTransparency false in
/-- The absolute calibrated loops, algebraic de Rham normalization and
quasi-period table determine the actual relative period gauge. -/
theorem nativeAffineCalibration_exists
    [Cell.Frames.Existence] [Cell.Frames.PeriodBC] [Geo.Comparison]
    (ω : Fin 2 → (X).HN 1) (fEmb : H.A →+* ℂ) (τ : ℍ) (w : ℂ) (h : (D).Pattern (Sp.pt fEmb) τ w)
    (hN : NativeAffineBasisNormalization ω fEmb) :
    Nonempty (NativeAffineCalibration ω (Sp.pt fEmb) τ w h) := by
  let L := scalePair (stdPair τ) w h.ne
  let s := weierstrassCalibrationModel (fEmb a) (fEmb d) (weierstrass_two_unit_map fEmb h2)
    (weierstrass_discriminant_unit_map fEmb hD)
  let u := weierstrassCalibrationCart a d fEmb h2 hD
  have e : (Sp.map fEmb).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt ((RingHom.id ℂ).comp fEmb) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
  let g := (Cell.Along.isCart_singleCart u).pullBEquiv ℚ 1 e
  have hm : MatchesLattice s (RingHom.id ℂ) L := weierstrassCalibrationModel_matches a d h2 h6 hD fEmb τ w h
  have hp : PrimitiveWP L (weierstrassZeta L) := fun _ hz => weierstrassZeta_hasDerivAt L hz
  obtain ⟨r,ℓ,hr,hTable,hDual,hCoords⟩ := affineEllipticCohomologyCalibrationWithLoops_of_primitive
    hm hp (movingQuasiPeriods_spec τ h.ne) (straightCycleShift τ w) (straightCycleShift_off_lattice τ h.ne)
  let m := relativeAffineLoopFrame_of_calibrated a d h2 h6 hD fEmb τ w h r ℓ hDual hCoords
  have hb (j : Fin 2) : (Cell.Along.singleCart u).pullB ℚ 1 e (m.basis j) = r.b j :=
    g.apply_symm_apply (r.b j)
  unfold NativeAffineBasisNormalization at hN
  have hFit : FitsPeriod (Sp.pt fEmb) m.basis ω r.period⁻¹ :=
    @fitsPeriod_of_calibratedCoeffs ℂ H.A Complex.instField H.ring
      ‹Geo.Comparison› ‹Cell.Frames.PeriodBC› s (RingHom.id ℂ) X fEmb
      (Cell.Along.singleCart u) (Cell.Along.isCart_singleCart u)
      e m.basis ω r hb (hN r.d hr)
  exact ⟨⟨m, r.period⁻¹, @hFit, hTable⟩⟩

end Bertrand325
