module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace Bertrand325

open WeierstrassCurve.Affine

section Halving

variable {F : Type} [Field F] [DecidableEq F] [NeZero (2 : F)]

/-- For an ordered triple of roots of a short cubic, its two non-leading
coefficients are the corresponding elementary symmetric functions. -/
theorem short_cubic_at_split_roots {W : WeierstrassCurve.Affine F} {u v w : F}
    (hsum : u + v + w = 0) (h₄ : W.a₄ = u * v + u * w + v * w)
    (h₆ : W.a₆ = -(u * v * w)) (x : F) :
    x ^ 3 + W.a₄ * x + W.a₆ = (x - u) * (x - v) * (x - w) := by
  rw [h₄, h₆]
  linear_combination x ^ 2 * hsum

private theorem split_short_equation {W : WeierstrassCurve.Affine F} {u v w : F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hsum : u + v + w = 0) (h₄ : W.a₄ = u * v + u * w + v * w)
    (h₆ : W.a₆ = -(u * v * w)) (x y : F) :
    W.Equation x y ↔ y ^ 2 = (x - u) * (x - v) * (x - w) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [h₁, h₂, h₃, zero_mul, add_zero, short_cubic_at_split_roots hsum h₄ h₆]

/-- The point at the labelled root is a genuine nonsingular point. -/
theorem split_short_root_nonsingular {W : WeierstrassCurve.Affine F} {u v w : F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hsum : u + v + w = 0) (h₄ : W.a₄ = u * v + u * w + v * w)
    (h₆ : W.a₆ = -(u * v * w)) (huv : u ≠ v) (huw : u ≠ w) :
    W.Nonsingular u 0 := by
  refine (WeierstrassCurve.Affine.nonsingular_iff' _ _).mpr
    ⟨(split_short_equation h₁ h₂ h₃ hsum h₄ h₆ u 0).mpr (by simp), Or.inl ?_⟩
  simp only [h₁, h₂, zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
  have hv : 3 * u ^ 2 + W.a₄ = (u - v) * (u - w) := by
    rw [h₄]
    linear_combination 2 * u * hsum
  rw [hv]
  exact mul_ne_zero (sub_ne_zero.mpr huv) (sub_ne_zero.mpr huw)

/-- A point at a simple root of a short cubic has order two. -/
theorem split_short_root_double_eq_zero {W : WeierstrassCurve.Affine F} {u : F}
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (h : W.Nonsingular u 0) :
    (2 : ℕ) • WeierstrassCurve.Affine.Point.some u 0 h = 0 := by
  rw [two_nsmul]
  exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    (by simp [WeierstrassCurve.Affine.negY, h₁, h₃])

private theorem square_root_sum_ne_zero {u v w r s : F}
    (hvw : v ≠ w) (hr : r ^ 2 = u - v) (hs : s ^ 2 = u - w) :
    r + s ≠ 0 := by
  intro h
  have h' : r = -s := by linear_combination h
  rw [h', neg_sq, hs] at hr
  exact hvw (by linear_combination hr)

private theorem square_root_nonzero {u v r : F} (huv : u ≠ v) (hr : r ^ 2 = u - v) :
    r ≠ 0 := by
  intro h
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hr
  exact huv (sub_eq_zero.mp hr.symm)

/-- The explicit half of the labelled root lies on the actual smooth affine
curve. -/
theorem split_short_half_nonsingular {W : WeierstrassCurve.Affine F} {u v w r s : F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hsum : u + v + w = 0) (h₄ : W.a₄ = u * v + u * w + v * w)
    (h₆ : W.a₆ = -(u * v * w)) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hr : r ^ 2 = u - v) (hs : s ^ 2 = u - w) :
    W.Nonsingular (u + r * s) (r * s * (r + s)) := by
  have hy : r * s * (r + s) ≠ 0 := mul_ne_zero
    (mul_ne_zero (square_root_nonzero huv hr) (square_root_nonzero huw hs))
    (square_root_sum_ne_zero hvw hr hs)
  refine (WeierstrassCurve.Affine.nonsingular_iff' _ _).mpr
    ⟨(split_short_equation h₁ h₂ h₃ hsum h₄ h₆ _ _).mpr ?_, Or.inr ?_⟩
  · have hv : u + r * s - v = r * (r + s) := by linear_combination -hr
    have hw : u + r * s - w = s * (r + s) := by linear_combination -hs
    rw [hv, hw]
    ring
  · simpa only [h₁, h₃, zero_mul, add_zero] using mul_ne_zero (NeZero.ne (2 : F)) hy

/-- Doubling the explicit half in the genuine affine group gives the
labelled nonzero two-torsion point. -/
theorem split_short_half_double {W : WeierstrassCurve.Affine F} {u v w r s : F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hsum : u + v + w = 0) (h₄ : W.a₄ = u * v + u * w + v * w)
    (h₆ : W.a₆ = -(u * v * w)) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hr : r ^ 2 = u - v) (hs : s ^ 2 = u - w) :
    (2 : ℕ) • WeierstrassCurve.Affine.Point.some (u + r * s) (r * s * (r + s))
      (split_short_half_nonsingular h₁ h₂ h₃ hsum h₄ h₆ huv huw hvw hr hs) =
    WeierstrassCurve.Affine.Point.some u 0
      (split_short_root_nonsingular h₁ h₂ h₃ hsum h₄ h₆ huv huw) := by
  let x := u + r * s
  let y := r * s * (r + s)
  have hy : y ≠ 0 := mul_ne_zero
    (mul_ne_zero (square_root_nonzero huv hr) (square_root_nonzero huw hs))
    (square_root_sum_ne_zero hvw hr hs)
  have hden : (2 : F) * y ≠ 0 := mul_ne_zero (NeZero.ne (2 : F)) hy
  have hneg : W.negY x y = -y := by
    simp [WeierstrassCurve.Affine.negY, h₁, h₃]
  have hnot : y ≠ W.negY x y := by
    rw [hneg]
    intro he
    apply hden
    linear_combination he
  have hslope : W.slope x x y y = r + s := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hnot, hneg, h₁, h₂]
    simp only [zero_mul, mul_zero, add_zero, sub_zero]
    rw [show y - -y = 2 * y by ring]
    apply (div_eq_iff hden).mpr
    change 3 * (u + r * s) ^ 2 + W.a₄ = (r + s) * (2 * (r * s * (r + s)))
    rw [h₄]
    calc
      _ = (u + r * s - u) * (u + r * s - v) + (u + r * s - u) * (u + r * s - w) +
          (u + r * s - v) * (u + r * s - w) := by
          linear_combination (2 * (u + r * s)) * hsum
      _ = _ := by
        have hv : u + r * s - v = r * (r + s) := by linear_combination -hr
        have hw : u + r * s - w = s * (r + s) := by linear_combination -hs
        rw [hv, hw]
        ring
  have hx : W.addX x x (r + s) = u := by
    simp only [WeierstrassCurve.Affine.addX, h₁, h₂, zero_mul, add_zero, sub_zero, x]
    linear_combination hr + hs - hsum
  have hy' : W.addY x x y (r + s) = 0 := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx,
      WeierstrassCurve.Affine.negY, h₁, h₃, zero_mul, sub_zero, x, y]
    ring
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hnot,
    WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨by rw [hslope, hx], by rw [hslope, hy']⟩

end Halving

end Bertrand325
