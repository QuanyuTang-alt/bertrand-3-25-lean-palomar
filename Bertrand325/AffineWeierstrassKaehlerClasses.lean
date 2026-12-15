module

public import Bertrand325.AffineOneFormHN
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineWeierstrassCalibrationProbe
import OAI.NumberTheory.Transcendence.Geo.Log.SecBC
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import OAI.NumberTheory.Transcendence.Modularity.EC.Infinitesimal

@[expose] public noncomputable section

namespace Bertrand325

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Opposite Geo LogFam LogSch Cell
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open scoped KaehlerDifferential AlgebraicGeometry

variable {K : Type} [Field K] (s : ShortWeierstrassModel K)

theorem weierstrassCalibration_finiteType : Algebra.FiniteType K (A s) := by
  have h : LocallyOfFiniteType (U s).π := inferInstance
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (A s)))) at h
  exact RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType)).mp h)

theorem weierstrassCalibration_smooth : Smooth (Sp.map (algebraMap K (A s))) := by
  change Smooth (U s).π
  rw [← (j s).over]
  infer_instance

private theorem weierstrassCalibration_rdim_at (z : (U s).X) :
    (U s).π.rdim z = 1 := by
  rw [← (j s).over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale,
    zero_add, s.ellipticCurve.rdim]

theorem weierstrassCalibration_rdim (z : Sp (A s)) :
    (Sp.map (algebraMap K (A s))).rdim z = 1 :=
  weierstrassCalibration_rdim_at s (show (U s).X from z)

private def calibrationFormMap :
    Ω[A s⁄K] →ₛₗ[(iso s).toRingHom] W s :=
  ((rdAllows (RingHom.id K) (iso s).toRingHom
    (RingHom.ext (iso_inc s))).pieceMap 1).comp (affineKaehlerDegreeOne K (A s)).toLinearMap

private theorem calibrationFormMap_D (z : A s) :
    calibrationFormMap s (KaehlerDifferential.D K (A s) z) = (D s).dx₁ (iso s z) := by
  change ((rdAllows (RingHom.id K) (iso s).toRingHom
    (RingHom.ext (iso_inc s))).pieceMap 1) (affineKaehlerDegreeOne K (A s)
      (KaehlerDifferential.D K (A s) z)) = _
  rw [affineKaehlerDegreeOne_D, Diff.Allows.pieceMap_dx₁]
  rfl

variable [Algebra.FiniteType K (A s)]

set_option backward.isDefEq.respectTransparency false in
private theorem calibration_sections (ω : Ω[A s⁄K]) :
    affineKahlerSections K (A s) ω = ingo (U s) (calibrationFormMap s ω) := by
  let F := Functor.obj (LogFam.ofSFT (Sp K)) (U s)
  have he : (iso s).toRingHom.comp (algebraMap K (A s)) =
      (k s).comp (RingHom.id K) := RingHom.ext (iso_inc s)
  let e := rdAllows (RingHom.id K) (iso s).toRingHom he
  have hcoord (z : A s) :
      (𝟙 F : F ⟶ F).hom.hom.rawMap ((affineRingCoord K (A s)).coords z) =
        F.globalCoord.coords (iso s z) := by
    change (𝟙 (Sp (A s)) : Sp (A s) ⟶ Sp (A s)).rawMap
      ((𝟙 (Sp (A s)) : Sp (A s) ⟶ Sp (A s)).spCoord z) = _
    funext t
    rw [Scheme.Hom.id_rawMap, RingHom.id_apply, Scheme.Hom.spCoord_def,
      Scheme.Hom.id_rawMap, RingHom.id_apply, F.globalCoord_coords]
    exact Sp.raw_eq_germ z t
  have h := (affineRingCoord K (A s)).map_toSec F.globalCoord (𝟙 F) e
    hcoord 1 (affineKaehlerDegreeOne K (A s) ω)
  change (LogFam.Map.sec (𝟙 F)).f 1 (affineKahlerSections K (A s) ω) =
    ingo (U s) (calibrationFormMap s ω) at h
  rw [LogFam.Map.sec_id, Cx.Hom.id_f, AddMonoidHom.id_apply] at h
  exact h

variable [Smooth (Sp.map (algebraMap K (A s)))]
  (hdim : ∀ z : Sp (A s), (Sp.map (algebraMap K (A s))).rdim z = 1)

set_option backward.isDefEq.respectTransparency false in
private theorem calibration_affineKaehlerHD_mk (ω : Ω[A s⁄K]) :
    (Cell.single (U s)).fromN 1
      (affineKaehlerHN K (A s) hdim (Submodule.Quotient.mk ω)) =
      clas (ingo (U s) (calibrationFormMap s ω)) := by
  apply (Cell.singleD 1 (U s)).injective
  change (Cell.singleD 1 (SFT.aff K (A s))) ((Cell.single (SFT.aff K (A s))).fromN 1
    (affineKaehlerHN K (A s) hdim (Submodule.Quotient.mk ω))) = _
  rw [Cell.singleD_fromN, affineKaehlerHN_mk]
  erw [SFT.singleD_formsD, calibration_sections]
  change ((dRunit K).app (op (U s))).H 1
    (((Ninto K).app (op (U s))).H 1 ((forms (U s)).cl
      (ingo (U s) (calibrationFormMap s ω)))) = _
  rw [dRforms, Cx.NatX.comp_app, Cx.Hom.comp_H]
  rfl

/-- The de Rham classes in the actual affine calibration are the images of
the native Kähler differential and its negative abscissa moment. -/
theorem IsAffineNormalizedBasis.eq_classes_of_kaehler
    {d : Module.Basis (Fin 2) K ((Cell.single (U s)).HD 1)}
    (hd : IsAffineNormalizedBasis s d) (ω : Ω[A s⁄K])
    (hx : (2 * Modularity.EC.Chart.y s.ellipticCurve) • ω =
      KaehlerDifferential.D K (A s) (Modularity.EC.Chart.x s.ellipticCurve))
    (hy : (3 * Modularity.EC.Chart.x s.ellipticCurve ^ 2 - incl s s.a) • ω =
      KaehlerDifferential.D K (A s) (Modularity.EC.Chart.y s.ellipticCurve)) :
    d 0 = (Cell.single (U s)).fromN 1
        (affineKaehlerHN K (A s) hdim (Submodule.Quotient.mk ω)) ∧
    d 1 = (Cell.single (U s)).fromN 1 (affineKaehlerHN K (A s) hdim
        (Submodule.Quotient.mk (-(Modularity.EC.Chart.x s.ellipticCurve • ω)))) := by
  have hx' := congrArg (calibrationFormMap s) hx
  have hy' := congrArg (calibrationFormMap s) hy
  rw [map_smulₛₗ, calibrationFormMap_D] at hx' hy'
  have hp : (iso s) (2 * Modularity.EC.Chart.y s.ellipticCurve) = p s := by simp [p, y, map_ofNat]
  have hq : (iso s) (3 * Modularity.EC.Chart.x s.ellipticCurve ^ 2 - incl s s.a) = q s := by
    simp [q, x, c, iso_inc, map_ofNat]
  obtain ⟨h0, h1⟩ := hd.eq_classes_of_differentials (calibrationFormMap s ω)
    (by rw [← hp]; exact hx'.symm)
    (by rw [← hq]; exact hy'.symm)
  rw [calibration_affineKaehlerHD_mk, calibration_affineKaehlerHD_mk, map_neg, map_smulₛₗ]
  exact ⟨h0, h1⟩

end Bertrand325

#print axioms Bertrand325.IsAffineNormalizedBasis.eq_classes_of_kaehler
