module

public import Bertrand325.CalibratedRelativeBasis
public import Bertrand325.NativeAffineCalibration
public import Bertrand325.LevelHallAnchorPattern
public import Bertrand325.LevelWeierstrassFamily
public import Bertrand325.NativeEllipticLevel

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Matrix Module PeriodPair UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open PeriodBounds MarkedSystems GeometricFamilies
open scoped Topology UpperHalfPlane

instance ellipticLevelBase_isDomain {F κ : Type} [Field F] [CharZero F] [Fintype κ] :
    IsDomain (EllipticLevelBase F κ) :=
  Localization.Away.isDomain ellipticLevelOpenPolynomial_ne_zero

instance ellipticLevelBase_charZero {F κ : Type} [Field F] [CharZero F] [Fintype κ] :
    CharZero (EllipticLevelBase F κ) :=
  charZero_of_injective_algebraMap (algebraMap F (EllipticLevelBase F κ)).injective

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {n : ℕ}
variable [Geo.Comparison] [Cell.Frames.Existence] [Cell.Frames.PeriodBC]
variable (I : E) (hI : I ^ 2 = -1) (τ : Fin n → ℍ)
variable [IsNoetherianRing (ellipticLevelHall E I hI τ).A]

local notation "H" => ellipticLevelHall E I hI τ
local notation "a" i => ellipticLevelCoefficient I i 0
local notation "b" i => ellipticLevelCoefficient I i 1
local notation "h2" => ellipticLevelBase_two_isUnit E
local notation "h6" => ellipticLevelBase_six_isUnit (E := E) (κ := Fin n)
local notation "hD" i => ellipticLevelCoefficient_discriminant_isUnit I hI i
local notation "dR" i => weierstrassRelativeBasis (a i) (b i) h2 (hD i)
local notation "cub" i => weierstrassCubicModel (a i) (b i) h6 (hD i)

set_option backward.isDefEq.respectTransparency false in
theorem everyLevelEllipticCalibration (i : Fin n) (s : (Sp (H).A).pt ℂ) (z : ℍ) (w : ℂ)
    (hp : (cub i).Pattern s z w) :
    Nonempty (NativeAffineCalibration («H» := H) («a» := a i) («d» := b i)
      («h2» := h2) («h6» := h6) («hD» := hD i) (dR i) s z w hp) := by
  obtain ⟨f, rfl⟩ : ∃ f : (H).A →+* ℂ, Sp.pt f = s :=
    ⟨s.toRingHom, Sp.pt_toRingHom s⟩
  exact nativeAffineCalibration_exists («H» := H) («a» := a i) («d» := b i)
    («h2» := h2) («h6» := h6) («hD» := hD i) (dR i) f z w hp
    (fun r hr => weierstrassCalibrationCart_specialization (a i) (b i) f h2 (hD i) hr)

set_option backward.isDefEq.respectTransparency false in
theorem levelElliptic_normalizedBasis_at_anchor (i : Fin n) :
    let f := ((H).loc (H).zero).toRingHom
    let s := weierstrassCalibrationModel (f (a i)) (f (b i))
      (weierstrass_two_unit_map f h2) (weierstrass_discriminant_unit_map f (hD i))
    ∃ basis : Basis (Fin 2) ℂ ((Cell.single (U s)).HD 1), IsAffineNormalizedBasis s basis := by
  let f := ((H).loc (H).zero).toRingHom
  have hp : (cub i).Pattern (Sp.pt f) (τ i) 1 :=
    ellipticLevelHall_anchor_pattern I hI τ i (cub i) rfl rfl
  let P := scalePair (stdPair (τ i)) 1 hp.ne
  have hL := weierstrassCalibrationModel_matches (a i) (b i) h2 h6 (hD i) f (τ i) 1 hp
  have hPrim : PrimitiveWP P (weierstrassZeta P) := fun _ h => weierstrassZeta_hasDerivAt P h
  obtain ⟨r, _, hr, _, _, _⟩ := affineEllipticCohomologyCalibrationWithLoops_of_primitive
    hL hPrim (movingQuasiPeriods_spec (τ i) hp.ne) (straightCycleShift (τ i) 1)
    (straightCycleShift_off_lattice (τ i) hp.ne)
  exact ⟨r.d, hr⟩

end Bertrand325
