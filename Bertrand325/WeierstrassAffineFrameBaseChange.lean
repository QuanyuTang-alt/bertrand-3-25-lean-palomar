module

public import Bertrand325.WeierstrassAffineBaseChange
public import Bertrand325.WeierstrassAffineECChart
public import OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame

variable {K R A : Type} [Field K] [CommRing R] [CommRing A]

/-- The same short equation in the comparison library's coefficient convention. -/
def weierstrassCalibrationModel (a b : K) (h2 : IsUnit (2 : K))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) : ShortWeierstrassModel K where
  a := -a
  b := b
  ell := by
    rw [neg_neg]
    exact (weierstrassShortEC a b h2 hD).elliptic

theorem weierstrassCalibrationCurve_eq (a b : K) (h2 : IsUnit (2 : K))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    (weierstrassCalibrationModel a b h2 hD).ellipticCurve = weierstrassShortEC a b h2 hD := by
  apply Modularity.EC.ext
  all_goals simp [ShortWeierstrassModel.ellipticCurve,weierstrassCalibrationModel,weierstrassShortEC]

def weierstrassCalibrationRingEquiv (a b : K) (h2 : IsUnit (2 : K))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    EllipticAffineRing a b ≃ₐ[K]
      (weierstrassCalibrationModel a b h2 hD).ellipticCurve.toAffine.CoordinateRing :=
  (weierstrassCalibrationCurve_eq a b h2 hD).symm ▸ weierstrassShortEC_affineRingEquiv a b h2 hD

theorem weierstrassCalibrationRingEquiv_x (a b : K) (h2 : IsUnit (2 : K))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    weierstrassCalibrationRingEquiv a b h2 hD
        (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      Modularity.EC.Chart.x (weierstrassCalibrationModel a b h2 hD).ellipticCurve := by
  let E := weierstrassShortEC a b h2 hD
  have step (E' : Modularity.EC K) (h : E = E') :
      (h ▸ weierstrassShortEC_affineRingEquiv a b h2 hD :
        EllipticAffineRing a b ≃ₐ[K] E'.toAffine.CoordinateRing)
          (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = Modularity.EC.Chart.x E' := by
    cases h
    exact weierstrassShortEC_affineRingEquiv_x a b h2 hD
  exact step _ (weierstrassCalibrationCurve_eq a b h2 hD).symm

theorem weierstrassCalibrationRingEquiv_y (a b : K) (h2 : IsUnit (2 : K))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    weierstrassCalibrationRingEquiv a b h2 hD
        (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
      Modularity.EC.Chart.y (weierstrassCalibrationModel a b h2 hD).ellipticCurve := by
  let E := weierstrassShortEC a b h2 hD
  have step (E' : Modularity.EC K) (h : E = E') :
      (h ▸ weierstrassShortEC_affineRingEquiv a b h2 hD :
        EllipticAffineRing a b ≃ₐ[K] E'.toAffine.CoordinateRing)
          (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = Modularity.EC.Chart.y E' := by
    cases h
    exact weierstrassShortEC_affineRingEquiv_y a b h2 hD
  exact step _ (weierstrassCalibrationCurve_eq a b h2 hD).symm

/-- Identifies the actual affine scheme with the affine chart used by
the short-Weierstrass cohomology frame. -/
def weierstrassCalibrationChartIso (a b : K) (h2 : IsUnit (2 : K))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    U (weierstrassCalibrationModel a b h2 hD) ≅ weierstrassAffineSFT a b h2 hD := by
  let s := weierstrassCalibrationModel a b h2 hD
  let e := weierstrassCalibrationRingEquiv a b h2 hD
  refine SFT.isoMk (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op) ?_
  change Sp.map e.toRingHom ≫ Sp.map (algebraMap K (EllipticAffineRing a b)) =
    Sp.map (algebraMap K (s.ellipticCurve.toAffine.CoordinateRing))
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext e.commutes)

theorem weierstrass_two_unit_map (c : R →+* A) (h2 : IsUnit (2 : R)) : IsUnit (2 : A) := by
  simpa only [map_ofNat] using h2.map c

theorem weierstrass_discriminant_unit_map (c : R →+* A) {a b : R}
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    IsUnit (4 * (c a) ^ 3 + 27 * (c b) ^ 2) := by
  simpa only [map_add, map_mul, map_pow, map_ofNat] using hD.map c

/-- The actual specialized affine comparison cell over the marked field
is Cartesian over the original affine geometric source. -/
def weierstrassCalibrationCart (a b : R) (c : R →+* K) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    SFT.Cart (Sp.map c)
      (U (weierstrassCalibrationModel (c a) (c b) (weierstrass_two_unit_map c h2)
        (weierstrass_discriminant_unit_map c hD))) (weierstrassAffineSFT a b h2 hD) := by
  let h2' := weierstrass_two_unit_map c h2
  let hD' := weierstrass_discriminant_unit_map c hD
  simpa only [Category.id_comp] using
    (SFT.Cart.ofIso (weierstrassCalibrationChartIso (c a) (c b) h2' hD')).comp
      (weierstrassAffineCart a b c h2 hD h2' hD')

end Bertrand325
