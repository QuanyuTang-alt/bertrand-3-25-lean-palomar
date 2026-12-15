module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

private lemma isUnit_four_of_six (h : IsUnit (6 : R)) : IsUnit (4 : R) := by
  have h2 : IsUnit (2 : R) :=
    isUnit_of_mul_isUnit_left (y := (3 : R)) (by
      rw [show (2 : R) * 3 = 6 by ring]; exact h)
  simpa only [show (2 : R) ^ 2 = 4 by ring] using h2.pow 2

/-- The actual upstream cubic attached to a short Weierstrass equation, in
coordinates (x, 2y) and with the same base and nonvanishing discriminant. -/
def weierstrassCubicModel (a b : R) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) : Cubic (Sp R) where
  p := Sp.raw (-4 * a)
  q := Sp.raw (-4 * b)
  rp _ _ := Sp.regAt_raw ..
  rq _ _ := Sp.regAt_raw ..
  six x := by
    have h := h6.map Sp.raw
    rw [map_ofNat] at h
    exact Pi.isUnit_iff.mp h x
  disc x := by
    have he : (-4 * a) ^ 3 - 27 * (-4 * b) ^ 2 =
        (- (4 : R) ^ 2) * (4 * a ^ 3 + 27 * b ^ 2) := by ring
    have h := ((isUnit_four_of_six h6).pow 2).neg.mul hD
    rw [← he] at h
    have hu : IsUnit (Sp.raw (-4 * a) ^ 3 - 27 * Sp.raw (-4 * b) ^ 2) := by
      simpa only [map_sub, map_pow, map_mul, map_ofNat] using h.map Sp.raw
    exact Pi.isUnit_iff.mp hu x

/-- The scaling by two is the same change of coordinates used by the
calibrated affine form dy = 2 d(y/2). -/
theorem weierstrassCubic_equation_scale (a b x y : R) :
    Cubic.eqn (-4 * a) (-4 * b) ![x, 2 * y, 1] =
      4 * (y ^ 2 - x ^ 3 - a * x - b) := by
  simp [Cubic.eqn]
  ring

end Bertrand325

