module

public import Bertrand325.LogLinear
public import Bertrand325.AlgebraicExponentials
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic

@[expose] public noncomputable section

open scoped UpperHalfPlane

namespace Bertrand325

/-- The first assertion of Corollary 1.3 in OpenAI's *Schanuel's conjecture*. -/
def LogarithmicIndependence : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (∀ i, IsAlgebraic ℚ (Complex.exp (z i))) → AlgebraicIndependent ℚ z

/-- Algebraic independence of the three logarithms from Corollary 1.3. -/
theorem logTuple_algebraicIndependent (hS : LogarithmicIndependence) {τ σ : ℍ}
    (hτ : IsAlgebraic ℚ (nome τ)) (hσ : IsAlgebraic ℚ (nome σ))
    (hi : ¬ MultiplicativelyDependent (nome τ) (nome σ)) :
    AlgebraicIndependent ℚ (logTuple τ σ) := by
  apply hS 3 _ (logTuple_linearIndependent hi)
  intro i
  fin_cases i
  · change IsAlgebraic ℚ (Complex.exp theta)
    rw [theta, Complex.exp_two_pi_mul_I]
    exact isAlgebraic_one
  · exact hτ
  · exact hσ

/-- The logarithmic corollary applies to every finite rational basis, including
bases obtained through rational combinations of the original logarithms. -/
theorem logBasis_algebraicIndependent {ι : Type} [Fintype ι]
    (hS : LogarithmicIndependence) (L : ι → ℂ) (hL : LinearIndependent ℚ L)
    {S : Set ℂ} (hSexp : ∀ z ∈ S, IsAlgebraic ℚ (Complex.exp z))
    (hspan : ∀ i, L i ∈ Submodule.span ℚ S) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) L := by
  let e := Fintype.equivFin ι
  have h := hS _ (L ∘ e.symm) (hL.comp e.symm e.symm.injective)
    (fun j => algebraic_exp_of_mem_span hSexp (hspan (e.symm j)))
  have he : (L ∘ e.symm) ∘ e = L := funext fun i => congrArg L (e.symm_apply_apply i)
  simpa only [he] using h.algebraicClosure.comp e e.injective

/-- A linearly independent family in the rational span of algebraically
independent numbers is itself algebraically independent. -/
theorem algebraicIndependent_of_linearIndependent_mem_span {ι κ : Type}
    (x : ι → ℂ) (hx : AlgebraicIndependent ℚ x)
    (y : κ → ℂ) (hy : LinearIndependent ℚ y)
    (hspan : ∀ j, y j ∈ Submodule.span ℚ (Set.range x)) :
    AlgebraicIndependent ℚ y := by
  classical
  have h (j : κ) : ∃ c : ι →₀ ℚ, Finsupp.linearCombination ℚ x c = y j := by
    simpa only [Finsupp.linearCombination_apply] using
      (Finsupp.mem_span_range_iff_exists_finsupp).mp (hspan j)
  choose c hc using h
  let fy := Finsupp.linearCombination ℚ y
  have hfy : Function.Injective fy := linearIndependent_iff_injective_finsuppLinearCombination.mp hy
  obtain ⟨g, hg⟩ := fy.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hfy)
  let l := (Finsupp.linearCombination ℚ (MvPolynomial.X : κ → MvPolynomial κ ℚ)).comp g
  have hly (j : κ) : l (y j) = MvPolynomial.X j := by
    have hgy : g (y j) = Finsupp.single j 1 := by
      have hh := congrArg (fun f : (κ →₀ ℚ) →ₗ[ℚ] (κ →₀ ℚ) => f (Finsupp.single j 1)) hg
      simpa [fy, LinearMap.comp_apply, Finsupp.linearCombination_single] using hh
    simp [l, hgy, Finsupp.linearCombination_single]
  let a : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
    MvPolynomial.aeval (fun j => Finsupp.linearCombination ℚ MvPolynomial.X (c j))
  let b : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ := MvPolynomial.aeval (l ∘ x)
  have ha : (MvPolynomial.aeval x).comp a = MvPolynomial.aeval y := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [a, AlgHom.comp_apply, MvPolynomial.aeval_X]
    rw [← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination,
      show (MvPolynomial.aeval x).toLinearMap ∘ MvPolynomial.X = x from
        funext fun i => MvPolynomial.aeval_X x i, hc]
  have hb : b.comp a = AlgHom.id ℚ (MvPolynomial κ ℚ) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [a, AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
    rw [← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination,
      show b.toLinearMap ∘ MvPolynomial.X = l ∘ x from
        funext fun i => MvPolynomial.aeval_X (l ∘ x) i,
      Finsupp.linearCombination_linear_comp, LinearMap.comp_apply, hc, hly]
  have hleft : Function.LeftInverse b a := fun p =>
    congrArg (fun f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial κ ℚ => f p) hb
  change Function.Injective (MvPolynomial.aeval y)
  rw [← ha]
  intro p q hpq
  exact hleft.injective (hx (show MvPolynomial.aeval x (a p) = MvPolynomial.aeval x (a q) from hpq))

/-- The positive imaginary part of the lift gives rational independence. -/
theorem nomeLogPair_linearIndependent (τ : ℍ) :
    LinearIndependent ℚ ![theta, theta * (τ : ℂ)] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b h
  have h' : theta * ((a : ℂ) + (b : ℂ) * (τ : ℂ)) = 0 := by
    simp only [Algebra.smul_def] at h
    change (a : ℂ) * theta + (b : ℂ) * (theta * (τ : ℂ)) = 0 at h
    linear_combination h
  have hz := (mul_eq_zero.mp h').resolve_left theta_ne_zero
  have hi : (b : ℝ) * τ.im = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hz
  have hb : b = 0 := by exact_mod_cast (mul_eq_zero.mp hi).resolve_right τ.im_pos.ne'
  have ha : (a : ℂ) = 0 := by simpa [hb] using hz
  exact ⟨by exact_mod_cast ha, hb⟩

/-- Algebraic independence of the Tate period and one nome logarithm. -/
theorem nomeLogPair_algebraicIndependent (hS : LogarithmicIndependence) {τ : ℍ}
    (hτ : IsAlgebraic ℚ (nome τ)) : AlgebraicIndependent ℚ ![theta, theta * (τ : ℂ)] := by
  apply hS 2 _ (nomeLogPair_linearIndependent τ)
  intro i
  fin_cases i
  · change IsAlgebraic ℚ (Complex.exp theta)
    rw [theta, Complex.exp_two_pi_mul_I]
    exact isAlgebraic_one
  · exact hτ

end Bertrand325
