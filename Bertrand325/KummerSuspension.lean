module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial

/-- The affine Kummer suspension, with a fourth coordinate imposing `z ≠ 0`. -/
def kummerEquation {K : Type*} [CommRing K] (α : K) : MvPolynomial (Fin 4) K :=
  X 0 * X 1 - (X 2 - 1) * (X 2 - C α)

/-- The equation imposing invertibility of the base coordinate `z`. -/
def kummerUnitEquation {K : Type*} [CommRing K] : MvPolynomial (Fin 4) K :=
  X 2 * X 3 - 1

/-- On the suspension the two defining equations have independent gradients.
This is the pointwise Jacobian calculation; it does not identify its cohomology. -/
theorem kummer_jacobian_independent {K : Type*} [Field K] {α : K} (hα : α ≠ 1)
    (v : Fin 4 → K) (hF : eval v (kummerEquation α) = 0)
    (hG : eval v kummerUnitEquation = 0) (a b : K)
    (h : ∀ i, a * eval v (pderiv i (kummerEquation α)) +
      b * eval v (pderiv i kummerUnitEquation) = 0) : a = 0 ∧ b = 0 := by
  have hF' : v 0 * v 1 - (v 2 - 1) * (v 2 - α) = 0 := by
    simpa [kummerEquation] using hF
  have hG' : v 2 * v 3 - 1 = 0 := by
    simpa [kummerUnitEquation] using hG
  have hz : v 2 ≠ 0 := by
    intro hz
    simp [hz] at hG'
  have hb : b = 0 := by
    have h3 : b * v 2 = 0 := by
      simpa [kummerEquation, kummerUnitEquation, pderiv_mul, pderiv_C,
        pderiv_one, Pi.single_apply] using h 3
    exact (mul_eq_zero.mp h3).resolve_right hz
  refine ⟨?_, hb⟩
  by_contra ha
  have hy : a * v 1 = 0 := by
    simpa [hb, kummerEquation, pderiv_mul, pderiv_C, pderiv_one, Pi.single_apply] using h 0
  have hx : a * v 0 = 0 := by
    simpa [hb, kummerEquation, pderiv_mul, pderiv_C, pderiv_one, Pi.single_apply] using h 1
  have hz' : a * (-((v 2 - α) + (v 2 - 1))) = 0 := by
    simpa [hb, kummerEquation, pderiv_mul, pderiv_C, pderiv_one, Pi.single_apply,
      add_comm] using h 2
  have hv0 := (mul_eq_zero.mp hx).resolve_left ha
  have hv1 := (mul_eq_zero.mp hy).resolve_left ha
  have hprod : (v 2 - 1) * (v 2 - α) = 0 := by simpa [hv0, hv1] using hF'
  have hsum : (v 2 - α) + (v 2 - 1) = 0 := by
    exact neg_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left ha)
  rcases mul_eq_zero.mp hprod with h1 | hα'
  · rw [h1, add_zero] at hsum
    exact hα ((sub_eq_zero.mp hsum).symm.trans (sub_eq_zero.mp h1))
  · rw [hα', zero_add] at hsum
    exact hα ((sub_eq_zero.mp hα').symm.trans (sub_eq_zero.mp hsum))

end Bertrand325
