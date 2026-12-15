module

public import Bertrand325.EisensteinJets
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325
open scoped UpperHalfPlane
open ModularForm

/-- The algebraic numbers with their actual complex embedding. -/
abbrev ComplexAlgebraicNumbers := algebraicClosure ℚ ℂ

/-- The Eisenstein pair cannot be independent if the modular value is algebraic.
Thus an independence proof for the period-generated Eisenstein values can
supply the transcendence needed for the inverse jet formulas, without using a
separate Mahler–Manin assumption. -/
theorem transcendental_j_of_eisenstein_independent (τ : ℍ)
    (hE : AlgebraicIndependent ComplexAlgebraicNumbers ![E₄ τ, E₆ τ]) :
    Transcendental ℚ (j τ) := by
  intro hj
  let k := ComplexAlgebraicNumbers
  let x : k := ⟨j τ, mem_algebraicClosure_iff.mpr hj⟩
  let P : MvPolynomial (Fin 2) k :=
    MvPolynomial.C (x - 1728) * MvPolynomial.X 0 ^ 3 -
      MvPolynomial.C x * MvPolynomial.X 1 ^ 2
  have he : MvPolynomial.aeval ![E₄ τ, E₆ τ] P = (0 : ℂ) := by
    simp only [P, map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change (j τ - 1728) * (E₄ τ)^3 - j τ * (E₆ τ)^2 = 0
    have hdisc : (E₄ τ)^3 - (E₆ τ)^2 ≠ 0 := by
      intro hz
      apply ModularForm.discriminant_ne_zero τ
      rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, hz, zero_div]
    have h := (div_eq_iff hdisc).mp (j_eq_eisenstein τ).symm
    linear_combination -h
  have hz : P = 0 := hE.eq_zero_of_aeval_eq_zero P he
  have h1 := congrArg (MvPolynomial.eval ![(0 : k), 1]) hz
  have h2 := congrArg (MvPolynomial.eval ![(1 : k), 0]) hz
  have hx : x = 0 := by simpa [P] using h1
  have hh : (1728 : k) = 0 := by simpa [P, hx] using h2
  norm_num at hh

end Bertrand325
