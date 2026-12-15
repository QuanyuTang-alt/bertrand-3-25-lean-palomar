module

public import Bertrand325.EllipticPeriodGraph
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

variable {A : Type} [CommRing A]

theorem weierstrassGraphDiscriminant_isUnit (a b : A) (h₂ : IsUnit (2 : A))
    (hΔ : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    IsUnit ((-4 * a) ^ 3 - 27 * (-4 * b) ^ 2) := by
  rw [show (-4 * a) ^ 3 - 27 * (-4 * b) ^ 2 =
    (-(2 : A) ^ 4) * (4 * a ^ 3 + 27 * b ^ 2) by ring]
  exact ((h₂.pow 4).neg).mul hΔ

/-- The two coefficients in the original Weierstrass normalization and
the inverse discriminant, all as regular functions on the base chart. -/
def weierstrassGraphCoordinate (a b : A) (h₂ : IsUnit (2 : A))
    (hΔ : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) : Fin 3 → A :=
  let h := weierstrassGraphDiscriminant_isUnit a b h₂ hΔ
  ![-4 * a, -4 * b, (↑(h.unit⁻¹) : A)]

theorem weierstrassGraphCoordinate_inverse (a b : A) (h₂ : IsUnit (2 : A))
    (hΔ : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    ((-4 * a) ^ 3 - 27 * (-4 * b) ^ 2) * weierstrassGraphCoordinate a b h₂ hΔ 2 = 1 := by
  let h := weierstrassGraphDiscriminant_isUnit a b h₂ hΔ
  change ((-4 * a) ^ 3 - 27 * (-4 * b) ^ 2) * (↑(h.unit⁻¹) : A) = 1
  simpa only [h.unit_spec] using Units.mul_inv h.unit

/-- The three algebraic readouts give the actual lattice coefficients and
inverse discriminant at the marked fiber. -/
theorem weierstrassGraphCoordinate_at_lattice (a b : A) (h₂ : IsUnit (2 : A))
    (hΔ : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) (ev : A →+* ℂ) (P : PeriodPair)
    (ha : ev a = -P.g₂ / 4) (hb : ev b = -P.g₃ / 4) :
    (fun j => ev (weierstrassGraphCoordinate a b h₂ hΔ j)) =
      ![ellipticPeriodCoordinates P .g₂, ellipticPeriodCoordinates P .g₃,
        ellipticPeriodCoordinates P .discriminantInverse] := by
  have hg₂ : ev (-4 * a) = P.g₂ := by rw [map_mul, map_neg, map_ofNat, ha]; ring
  have hg₃ : ev (-4 * b) = P.g₃ := by rw [map_mul, map_neg, map_ofNat, hb]; ring
  funext j
  fin_cases j
  · exact hg₂
  · exact hg₃
  · have h := congrArg ev (weierstrassGraphCoordinate_inverse a b h₂ hΔ)
    simp only [map_mul, map_sub, map_pow, map_one, map_ofNat, hg₂, hg₃] at h
    exact eq_inv_of_mul_eq_one_right h

end Bertrand325
