module

public import Bertrand325.EllipticDifferenceRoots
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

/-- Three square roots of the differences of ordered two-torsion roots
are determined by two coordinates on a principal open of the affine plane. -/
theorem ellipticLevel_coordinates_of_roots {F : Type} [Field F] [CharZero F]
    (I x y z : F) (hI : I ^ 2 = -1) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : y ^ 2 = x ^ 2 + z ^ 2) :
    ∃ u t : F, u ≠ 0 ∧ t ≠ 0 ∧ 1 + t ^ 2 ≠ 0 ∧ 1 - t ^ 2 ≠ 0 ∧
      x = u * (1 + t ^ 2) / 2 ∧ y = u * t ∧ z = u * (1 - t ^ 2) / (2 * I) := by
  let u := x + I * z
  let v := x - I * z
  have huv : u * v = y ^ 2 := by
    dsimp [u, v]
    linear_combination -h - z ^ 2 * hI
  have hu : u ≠ 0 := fun he => (pow_ne_zero 2 hy) (by rw [← huv, he, zero_mul])
  have hni : I ≠ 0 := by
    intro hi
    norm_num [hi] at hI
  let t := y / u
  have ht : t ≠ 0 := div_ne_zero hy hu
  have hv : u * t ^ 2 = v := by
    rw [show t ^ 2 = y ^ 2 / u ^ 2 from div_pow _ _ _]
    rw [← huv]
    field_simp <;> ring
  have hX : x = u * (1 + t ^ 2) / 2 := by
    rw [mul_add, mul_one, hv]
    dsimp [u, v]
    ring
  have hY : y = u * t := by
    dsimp [t]
    field_simp <;> ring
  have hZ : z = u * (1 - t ^ 2) / (2 * I) := by
    rw [mul_sub, mul_one, hv]
    dsimp [u, v]
    field_simp <;> ring
  refine ⟨u, t, hu, ht, ?_, ?_, hX, hY, hZ⟩
  · intro ho
    exact hx (by rw [hX, ho, mul_zero, zero_div])
  · intro ho
    exact hz (by rw [hZ, ho, mul_zero, zero_div])

/-- The reverse coordinate change produces the relation and the three
nonzero roots. -/
theorem ellipticLevel_roots_of_coordinates {F : Type} [Field F] [CharZero F]
    (I u t : F) (hI : I ^ 2 = -1) (hu : u ≠ 0) (ht : t ≠ 0)
    (hplus : 1 + t ^ 2 ≠ 0) (hminus : 1 - t ^ 2 ≠ 0) :
    let x := u * (1 + t ^ 2) / 2
    let y := u * t
    let z := u * (1 - t ^ 2) / (2 * I)
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ y ^ 2 = x ^ 2 + z ^ 2 := by
  dsimp only
  have hni : I ≠ 0 := by
    intro hi
    norm_num [hi] at hI
  refine ⟨div_ne_zero (mul_ne_zero hu hplus) (by norm_num), mul_ne_zero hu ht,
    div_ne_zero (mul_ne_zero hu hminus) (mul_ne_zero (by norm_num) hni), ?_⟩
  simp only [div_pow, mul_pow, hI]
  ring

/-- The ordered roots of the short Weierstrass cubic are determined by
the squared differences and the absence of an x-squared coefficient. -/
theorem ellipticLevel_twoTorsion_of_differences {F : Type} [Field F] [CharZero F]
    (e₁ e₂ e₃ x y z : F) (hsum : e₁ + e₂ + e₃ = 0)
    (hx : x ^ 2 = e₁ - e₂) (hy : y ^ 2 = e₁ - e₃) (hz : z ^ 2 = e₂ - e₃) :
    y ^ 2 = x ^ 2 + z ^ 2 ∧
      e₃ = -(y ^ 2 + z ^ 2) / 3 ∧ e₂ = e₃ + z ^ 2 ∧ e₁ = e₃ + y ^ 2 := by
  refine ⟨by linear_combination hy - hx - hz, ?_, ?_, ?_⟩
  · linear_combination (hsum + hy + hz) / 3
  · linear_combination -hz
  · linear_combination -hy

end Bertrand325
