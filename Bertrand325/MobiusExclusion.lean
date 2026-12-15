module

public import Bertrand325.LogLinear
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic

@[expose] public noncomputable section

open scoped UpperHalfPlane
open MvPolynomial

namespace Bertrand325

/-- A rational fractional-linear relation would give an explicit nonzero
polynomial in the Tate period and the two nome logarithms. -/
def mobiusLogPolynomial (a b c d : ℚ) : MvPolynomial (Fin 3) ℚ :=
  C c * X 1 * X 2 + C d * X 0 * X 2 - C a * X 0 * X 1 - C b * X 0 ^ 2

private theorem mobiusLogPolynomial_ne_zero {a b c d : ℚ} (h : c ≠ 0 ∨ d ≠ 0) :
    mobiusLogPolynomial a b c d ≠ 0 := by
  intro hz
  have hc := congrArg (MvPolynomial.eval ![(0 : ℚ), 1, 1]) hz
  have hb := congrArg (MvPolynomial.eval ![(1 : ℚ), 0, 0]) hz
  have hd := congrArg (MvPolynomial.eval ![(1 : ℚ), 0, 1]) hz
  norm_num [mobiusLogPolynomial] at hc hb hd
  exact h.elim (fun h => h hc) (fun h => h (by linarith))

/-- Three independent logarithms exclude the bilinear period relation used for
rational Hodge homomorphisms. -/
theorem no_bilinear_period_relation_of_log_independence {τ σ : ℍ}
    (hind : AlgebraicIndependent ℚ (logTuple τ σ)) {a b c d : ℚ}
    (hcd : c ≠ 0 ∨ d ≠ 0) :
    (a : ℂ) * (τ : ℂ) + b ≠ ((c : ℂ) * (τ : ℂ) + d) * (σ : ℂ) := by
  intro h
  apply mobiusLogPolynomial_ne_zero hcd
  apply hind.eq_zero_of_aeval_eq_zero
  simp only [mobiusLogPolynomial, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
    logTuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change (c : ℂ) * (theta * (τ : ℂ)) * (theta * (σ : ℂ)) +
    (d : ℂ) * theta * (theta * (σ : ℂ)) - (a : ℂ) * theta * (theta * (τ : ℂ)) -
    (b : ℂ) * theta ^ 2 = 0
  linear_combination -theta ^ 2 * h

/-- The fractional-linear period exclusion follows from independence of the
three logarithms. -/
theorem no_mobius_of_log_independence {τ σ : ℍ}
    (hind : AlgebraicIndependent ℚ (logTuple τ σ)) {a b c d : ℚ}
    (hdet : a * d - b * c ≠ 0) (hden : (c : ℂ) * (τ : ℂ) + d ≠ 0) :
    (σ : ℂ) ≠ ((a : ℂ) * (τ : ℂ) + b) / ((c : ℂ) * (τ : ℂ) + d) := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_cases hc : c = 0
    · exact Or.inr fun hd => hdet (by simp [hc, hd])
    · exact Or.inl hc
  intro h
  apply no_bilinear_period_relation_of_log_independence hind hcd
  rw [mul_comm _ (σ : ℂ)]
  exact ((eq_div_iff hden).mp h).symm

/-- Algebraic independence of the Tate period and one logarithm excludes an
algebraic quotient. The quotient is the upper-half-plane parameter. -/
theorem transcendental_lift_of_log_independence {τ : ℍ}
    (hind : AlgebraicIndependent ℚ ![theta, theta * (τ : ℂ)]) :
    Transcendental ℚ (τ : ℂ) := by
  intro ht
  have h := hind.transcendental_adjoin (s := ({0} : Set (Fin 2))) (i := 1) (by simp)
  apply h
  have hθ : theta ∈ Algebra.adjoin ℚ (![theta, theta * (τ : ℂ)] '' ({0} : Set (Fin 2))) :=
    Algebra.subset_adjoin ⟨0, by simp, rfl⟩
  have hθalg : IsAlgebraic (Algebra.adjoin ℚ (![theta, theta * (τ : ℂ)] '' ({0} : Set (Fin 2)))) theta := by
    exact isAlgebraic_algebraMap (⟨theta, hθ⟩ : Algebra.adjoin ℚ _)
  exact hθalg.mul (ht.extendScalars (FaithfulSMul.algebraMap_injective ℚ _))

end Bertrand325
