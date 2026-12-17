module

public import Bertrand325.RelativeWeierstrassSpecialization
public import Bertrand325.KaehlerAlgebraMap
public import Bertrand325.AffineWeierstrassKaehlerClasses
public import Bertrand325.WeierstrassAffineFrameBaseChange
public import Bertrand325.AffineMapLocal
public import Bertrand325.CalibratedFitsPeriod

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open scoped KaehlerDifferential

section Absolute

variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
variable (a b : K) (h2 : IsUnit (2 : K)) (hΔ : IsUnit (4 * a ^ 3 + 27 * b ^ 2))

local notation "S" => EllipticAffineRing a b
local notation "s" => weierstrassCalibrationModel a b h2 hΔ
local notation "T" => A s
local notation "e" => weierstrassCalibrationRingEquiv a b h2 hΔ
local notation "C" => Cell.single (U s)
local notation "ω" => ellipticRegularForm K a b h2 hΔ

def weierstrassCalibrationIsoAlong :
    Cell.Along C (Cell.single (weierstrassAffineSFT a b h2 hΔ))
      (Sp.map (RingHom.id K)) :=
  (Cell.Along.vert (Cell.singleMap (weierstrassCalibrationChartIso a b h2 hΔ).hom)).cast Sp.map_id.symm

theorem calibrationRingEquiv_square :
    (e).toRingHom.comp (algebraMap K S) = (algebraMap K T).comp (RingHom.id K) :=
  RingHom.ext (e).commutes

set_option backward.isDefEq.respectTransparency false in
theorem weierstrassCalibrationIsoAlong_eq :
    weierstrassCalibrationIsoAlong a b h2 hΔ =
      Cell.Along.single (Sp.map (RingHom.id K)) (Sp.map (e).toRingHom)
        (affineRingSquare_over (RingHom.id K) (e).toRingHom (calibrationRingEquiv_square a b h2 hΔ)) := by
  apply Cell.Along.base_injective
  ext i j
  simp [weierstrassCalibrationIsoAlong, Cell.Along.single_base_f]
  rfl

theorem weierstrassCalibration_form_normalized :
    let v := kaehlerOfAlgHom (e).toAlgHom ω
    (2 * Modularity.EC.Chart.y (s).ellipticCurve) • v =
      KaehlerDifferential.D K T (Modularity.EC.Chart.x (s).ellipticCurve) ∧
    (3 * Modularity.EC.Chart.x (s).ellipticCurve ^ 2 - incl s (s).a) • v =
      KaehlerDifferential.D K T (Modularity.EC.Chart.y (s).ellipticCurve) := by
  have hx := congrArg (kaehlerOfAlgHom (e).toAlgHom) (elliptic_DX_regular K a b h2 hΔ)
  have hy := congrArg (kaehlerOfAlgHom (e).toAlgHom) (elliptic_DY_regular K a b h2 hΔ)
  have ex : e (ellipticX K a b) = Modularity.EC.Chart.x (s).ellipticCurve :=
    weierstrassCalibrationRingEquiv_x a b h2 hΔ
  have ey : e (ellipticY K a b) = Modularity.EC.Chart.y (s).ellipticCurve :=
    weierstrassCalibrationRingEquiv_y a b h2 hΔ
  rw [kaehlerOfAlgHom_D, map_smulₛₗ] at hx hy
  change KaehlerDifferential.D K T (e (ellipticX K a b)) =
    e (2 * ellipticY K a b) • kaehlerOfAlgHom (e).toAlgHom ω at hx
  change KaehlerDifferential.D K T (e (ellipticY K a b)) =
    e (3 * ellipticX K a b ^ 2 + algebraMap K S a) • kaehlerOfAlgHom (e).toAlgHom ω at hy
  rw [map_mul, map_ofNat, ex, ey] at hx
  rw [map_add, map_mul, map_pow, map_ofNat, ex, ey, AlgEquiv.commutes] at hy
  refine ⟨hx.symm, ?_⟩
  change (3 * Modularity.EC.Chart.x (s).ellipticCurve ^ 2 - algebraMap K T (-a)) •
    kaehlerOfAlgHom (e).toAlgHom ω = _
  rw [map_neg, sub_neg_eq_add]
  exact hy.symm

set_option backward.isDefEq.respectTransparency false in
theorem weierstrassCalibrationIsoAlong_frame
    {d : Basis (Fin 2) K ((C).HD 1)} (hd : IsAffineNormalizedBasis s d) (j : Fin 2) :
    (C).fromN 1 ((weierstrassCalibrationIsoAlong a b h2 hΔ).pullN 1
      (weierstrassRelativeBasis a b h2 hΔ j)) = d j := by
  haveI : Algebra.FinitePresentation K S := (ellipticAffine_smooth h2 hΔ).finitePresentation
  haveI : Algebra.FiniteType K T := weierstrassCalibration_finiteType s
  haveI : Smooth (Sp.map (algebraMap K S)) := by
    rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (ellipticAffine_smooth h2 hΔ)
  haveI : Smooth (Sp.map (algebraMap K T)) := weierstrassCalibration_smooth s
  have hdim := weierstrassCalibration_rdim s
  rw [weierstrassCalibrationIsoAlong_eq, weierstrassRelativeBasis_apply]
  have hpull := affineKaehlerHN_pull_mk (R := K) («S» := S) («T» := K) (U := T)
    (RingHom.id K) (e).toRingHom (calibrationRingEquiv_square a b h2 hΔ)
    (weierstrassAffine_rdim a b h2 hΔ) hdim (kaehlerOfAlgHom (e).toAlgHom)
    (kaehlerOfAlgHom_D (e).toAlgHom) (weierstrassRelativeFrameForm a b h2 hΔ j)
  calc
    _ = (C).fromN 1 (affineKaehlerHN K T hdim (Submodule.Quotient.mk
          (kaehlerOfAlgHom (e).toAlgHom (weierstrassRelativeFrameForm a b h2 hΔ j)))) :=
      congrArg ((C).fromN 1) hpull
    _ = d j := by
      obtain ⟨hx, hy⟩ := weierstrassCalibration_form_normalized a b h2 hΔ
      obtain ⟨h0, h1⟩ := IsAffineNormalizedBasis.eq_classes_of_kaehler s hdim hd
        (kaehlerOfAlgHom (e).toAlgHom ω) hx hy
      fin_cases j
      · exact h0.symm
      · change (C).fromN 1 (affineKaehlerHN K T hdim
          (Submodule.Quotient.mk (kaehlerOfAlgHom (e).toAlgHom (-(ellipticX K a b • ω))))) = _
        have hx' : (e).toAlgHom.toRingHom (ellipticX K a b) =
            Modularity.EC.Chart.x (s).ellipticCurve :=
          weierstrassCalibrationRingEquiv_x a b h2 hΔ
        have hform : kaehlerOfAlgHom (e).toAlgHom (-(ellipticX K a b • ω)) =
            -(Modularity.EC.Chart.x (s).ellipticCurve • kaehlerOfAlgHom (e).toAlgHom ω) := by
          rw [map_neg, map_smulₛₗ, hx']
        exact (congrArg (fun v : Ω[T⁄K] =>
          (C).fromN 1 (affineKaehlerHN K T hdim (Submodule.Quotient.mk v))) hform).trans h1.symm

end Absolute

section Relative

variable {R K : Type} [Field K] [CharZero K] [Algebra ℚ K]
  [CommRing R] [IsDomain R] [CharZero R] [Algebra ℚ R]
variable (a b : R) (f : R →+* K) (h2 : IsUnit (2 : R))
  (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2))

local notation "h₂" => weierstrass_two_unit_map f h2
local notation "hΔ" => weierstrass_discriminant_unit_map f hD
local notation "s" => weierstrassCalibrationModel (f a) (f b) h₂ hΔ
local notation "C" => Cell.single (U s)
theorem calibrationCart_base_eq :
    Sp.map (RingHom.id K) ≫ Sp.map f = Sp.map f := by
  rw [Sp.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem weierstrassCalibrationCart_along :
    Cell.Along.singleCart (weierstrassCalibrationCart a b f h2 hD) =
      (weierstrassCalibrationIsoAlong (f a) (f b) h₂ hΔ).comp'
        (Cell.Along.singleCart (weierstrassAffineRingCart a b f h2 hD h₂ hΔ))
        (Sp.map f) (calibrationCart_base_eq f) := by
  simp only [weierstrassCalibrationIsoAlong_eq, Cell.Along.singleCart, Cell.Along.single_comp']
  apply Cell.Along.base_injective
  ext i j
  simp only [Cell.Along.single_base_f]
  change FreeAbelianGroup.of ((weierstrassCalibrationChartIso (f a) (f b) h₂ hΔ).hom.hom ≫
    weierstrassAffineMap a b f) = FreeAbelianGroup.of _
  rw [weierstrassAffineMap_eq_ring_specialization]
  rfl

/-- The de Rham basis of the calibrated fiber is the specialization of the
two algebraic relative classes over the entire coefficient base. -/
theorem weierstrassCalibrationCart_specialization
    {d : Basis (Fin 2) K ((C).HD 1)} (hd : IsAffineNormalizedBasis s d) (j : Fin 2) :
    (C).fromN 1 ((Cell.Along.singleCart (weierstrassCalibrationCart a b f h2 hD)).pullN 1
      (weierstrassRelativeBasis a b h2 hD j)) = d j := by
  rw [weierstrassCalibrationCart_along,
    Cell.Along.pullN_comp' _ _ f (calibrationCart_base_eq f), weierstrassRelativeBasis_pull]
  exact weierstrassCalibrationIsoAlong_frame (f a) (f b) h₂ hΔ hd j

/-- The calibrated relative forms give the two coordinates in the chosen fiber basis. -/
theorem weierstrassCalibrationCart_coordinates
    {d : Basis (Fin 2) K ((C).HD 1)} (hd : IsAffineNormalizedBasis s d) :
    CalibratedDeRhamCoordinates (Cell.Along.singleCart (weierstrassCalibrationCart a b f h2 hD))
      (weierstrassRelativeBasis a b h2 hD) d :=
  fun j => weierstrassCalibrationCart_specialization a b f h2 hD hd j

end Relative
end Bertrand325
