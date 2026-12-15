module

public import Bertrand325.ComparisonFiniteCover
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public noncomputable section

namespace Bertrand325

open Filter MvPolynomial
open scoped Topology

/-- Polynomial coordinates, including a fixed rational matrix gauge, can
read the period tuple from a larger affine comparison chart. -/
def comparisonPolynomialReadout {K ι κ : Type} [Field K] [Algebra K ℂ]
    (f : ι → MvPolynomial κ K) (w : κ → ℂ) : ι → ℂ :=
  fun i => aeval w (f i)

theorem continuous_comparisonPolynomialReadout {K ι κ : Type} [Field K] [Algebra K ℂ]
    (f : ι → MvPolynomial κ K) : Continuous (comparisonPolynomialReadout f) := by
  apply continuous_pi
  intro i
  simpa only [comparisonPolynomialReadout, aeval_def, eval_map] using
    (MvPolynomial.continuous_eval ((f i).map (algebraMap K ℂ)))

theorem comparisonIsolation_of_polynomialReadout {K ι κ I : Type}
    [Field K] [Algebra K ℂ] (f : ι → MvPolynomial κ K)
    {G : Set (ι → ℂ)} {H : Set (κ → ℂ)} {q : κ → ℂ}
    (P : I → MvPolynomial ι K) (s : Finset I)
    (hmap : Set.MapsTo (comparisonPolynomialReadout f) H G)
    (hfinite : (H ∩ {w | comparisonPolynomialReadout f w =
      comparisonPolynomialReadout f q}).Finite)
    (hiso : ∀ᶠ z in 𝓝 (comparisonPolynomialReadout f q), z ∈ G →
      (∀ i ∈ s, aeval z (P i) = 0) → z = comparisonPolynomialReadout f q) :
    ∀ᶠ w in 𝓝 q, w ∈ H →
      (∀ i ∈ s, aeval w (bind₁ f (P i)) = 0) → w = q := by
  let S := (H ∩ {w | comparisonPolynomialReadout f w =
    comparisonPolynomialReadout f q}) \ {q}
  have hq : q ∈ Sᶜ := by simp [S]
  have hi := (continuous_comparisonPolynomialReadout f).continuousAt.eventually hiso
  filter_upwards [hfinite.sdiff.isClosed.isOpen_compl.mem_nhds hq, hi] with w hw hi hwH heq
  have hread := hi (hmap hwH) (fun i h => by
    change aeval (fun j => aeval w (f j)) (P i) = 0
    exact (aeval_bind₁ w f (P i)).symm.trans (heq i h))
  by_contra hn
  exact hw ⟨⟨hwH, hread⟩, hn⟩

theorem trdeg_adjoin_comparisonPolynomialReadout {K ι κ : Type} [Field K] [Algebra K ℂ]
    (f : ι → MvPolynomial κ K) (q : κ → ℂ)
    (h : ∀ j, IsAlgebraic
      (IntermediateField.adjoin K (Set.range (comparisonPolynomialReadout f q))) (q j)) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range q)) =
      Algebra.trdeg K
        (IntermediateField.adjoin K (Set.range (comparisonPolynomialReadout f q))) := by
  let F := IntermediateField.adjoin K (Set.range (comparisonPolynomialReadout f q))
  let E := IntermediateField.adjoin K (Set.range q)
  have hFE : F ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    have hr : comparisonPolynomialReadout f q i ∈ (aeval q : MvPolynomial κ K →ₐ[K] ℂ).range :=
      ⟨f i, rfl⟩
    rw [aeval_range] at hr
    exact (Algebra.adjoin_le (S := E.toSubalgebra)
      (show Set.range q ⊆ E by exact IntermediateField.subset_adjoin K _)) hr
  have halg : Algebra.IsAlgebraic F (IntermediateField.extendScalars hFE) := by
    rw [IntermediateField.extendScalars_adjoin hFE]
    apply IntermediateField.isAlgebraic_adjoin
    rintro _ ⟨i, rfl⟩
    exact (h i).isIntegral
  letI : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
  letI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' rfl
  have htr : Algebra.trdeg F E = 0 := @trdeg_eq_zero F E _ _ _ halg
  change Algebra.trdeg K E = Algebra.trdeg K F
  simpa only [htr, add_zero] using (trdeg_add_eq K F (A := E)).symm

/-- Polynomial operations preserve algebraicity over the comparison field
when their coordinate values and coefficients are algebraic over it. -/
theorem aeval_isIntegral_of_coordinates {K F ι : Type}
    [Field K] [Field F] [Algebra K ℂ] [Algebra F ℂ]
    (x : ι → ℂ) (P : MvPolynomial ι K)
    (hK : ∀ a : K, IsIntegral F (algebraMap K ℂ a))
    (hx : ∀ i, IsIntegral F (x i)) :
    IsIntegral F (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using hK a
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP => simpa only [map_mul, aeval_X] using hP.mul (hx i)

end Bertrand325
