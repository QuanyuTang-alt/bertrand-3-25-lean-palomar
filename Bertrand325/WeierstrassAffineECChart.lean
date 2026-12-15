module

public import Bertrand325.WeierstrassProjectiveSNC
public import Bertrand325.WeierstrassOpenAIECBase
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial
open scoped Polynomial

variable {R : Type} [CommRing R]

theorem weierstrassShortEC_affineEquation (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    weierstrassInfinityCoordinates R (ellipticAffineEquation a b) =
      (weierstrassShortEC a b h2 hD).toAffine.polynomial := by
  simp only [ellipticAffineEquation, map_sub, map_pow, map_add, map_mul,
    weierstrassInfinityCoordinates_x, weierstrassInfinityCoordinates_z,
    weierstrassInfinityCoordinates_C, weierstrassShortEC, WeierstrassCurve.toAffine,
    WeierstrassCurve.Affine.polynomial, map_zero, zero_mul, add_zero, zero_add, Polynomial.C_mul,
    Polynomial.C_add, Polynomial.C_pow]

set_option backward.isDefEq.respectTransparency false in
/-- The affine quotient used for the geometric source is the usual
one-polynomial coordinate ring of the very same short elliptic curve. -/
def weierstrassShortEC_affineRingEquiv (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    EllipticAffineRing a b ≃ₐ[R] (weierstrassShortEC a b h2 hD).toAffine.CoordinateRing where
  toRingEquiv := Ideal.quotientEquiv _ _ (weierstrassInfinityCoordinates R).toRingEquiv (by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun p : (R[X])[X] => Ideal.span {p})
      (weierstrassShortEC_affineEquation a b h2 hD).symm)
  commutes' r := by
    let f := (weierstrassShortEC a b h2 hD).toAffine.polynomial
    change AdjoinRoot.mk f (weierstrassInfinityCoordinates R (MvPolynomial.C r)) =
      AdjoinRoot.mk f (Polynomial.C (Polynomial.C r))
    rw [weierstrassInfinityCoordinates_C]

theorem weierstrassShortEC_affineRingEquiv_x (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    weierstrassShortEC_affineRingEquiv a b h2 hD
      (Ideal.Quotient.mk (Ideal.span {ellipticAffineEquation a b}) (MvPolynomial.X 0)) =
      AdjoinRoot.of (weierstrassShortEC a b h2 hD).toAffine.polynomial Polynomial.X := by
  change AdjoinRoot.mk _ (weierstrassInfinityCoordinates R (MvPolynomial.X 0)) = _
  rw [weierstrassInfinityCoordinates_x]
  rfl

theorem weierstrassShortEC_affineRingEquiv_y (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    weierstrassShortEC_affineRingEquiv a b h2 hD
      (Ideal.Quotient.mk (Ideal.span {ellipticAffineEquation a b}) (MvPolynomial.X 1)) =
      AdjoinRoot.root (weierstrassShortEC a b h2 hD).toAffine.polynomial := by
  change AdjoinRoot.mk _ (weierstrassInfinityCoordinates R (MvPolynomial.X 1)) = _
  rw [weierstrassInfinityCoordinates_z, AdjoinRoot.mk_X]

end Bertrand325
