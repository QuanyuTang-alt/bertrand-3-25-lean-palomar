module

public import Bertrand325.EllipticPeriodGraph
public import Bertrand325.Logarithms
public import Bertrand325.MobiusExclusion
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open scoped UpperHalfPlane

/-- A stated consequence of the OpenAI Schanuel paper gives the two period
exclusions used in the computation of the pure group. -/
theorem period_exclusions_of_logarithmicIndependence {κ : Type} (τ : κ → ℍ)
    (hS : LogarithmicIndependence) (hτ : ∀ i, IsAlgebraic ℚ (nome (τ i)))
    (hind : Pairwise (fun i j => ¬ MultiplicativelyDependent (nome (τ i)) (nome (τ j)))) :
    (∀ i, Transcendental ℚ (τ i : ℂ)) ∧
      ∀ i j, i ≠ j → ∀ a b c d : ℚ, c ≠ 0 ∨ d ≠ 0 →
        (a : ℂ) * (τ i : ℂ) + b ≠ ((c : ℂ) * (τ i : ℂ) + d) * (τ j : ℂ) := by
  refine ⟨fun i => transcendental_lift_of_log_independence (nomeLogPair_algebraicIndependent hS (hτ i)),
    fun i j hij a b c d hcd => ?_⟩
  exact no_bilinear_period_relation_of_log_independence
    (logTuple_algebraicIndependent hS (hτ i) (hτ j) (hind hij)) hcd

/-- The manuscript's period exclusions follow from independence of its
logarithmic basis. The lifts may be arbitrary rational combinations of it. -/
theorem period_exclusions_of_log_span {ι κ : Type} (L : ι → ℂ) (τ : κ → ℍ)
    (hL : AlgebraicIndependent ℚ (Option.elim' theta L))
    (hspan : ∀ i, theta * (τ i : ℂ) ∈ Submodule.span ℚ (Set.range (Option.elim' theta L)))
    (hind : Pairwise (fun i j => ¬ MultiplicativelyDependent (nome (τ i)) (nome (τ j)))) :
    (∀ i, Transcendental ℚ (τ i : ℂ)) ∧
      ∀ i j, i ≠ j → ∀ a b c d : ℚ, c ≠ 0 ∨ d ≠ 0 →
        (a : ℂ) * (τ i : ℂ) + b ≠ ((c : ℂ) * (τ i : ℂ) + d) * (τ j : ℂ) := by
  have hθ : theta ∈ Submodule.span ℚ (Set.range (Option.elim' theta L)) :=
    Submodule.subset_span ⟨none, rfl⟩
  constructor
  · intro i
    apply transcendental_lift_of_log_independence
    apply algebraicIndependent_of_linearIndependent_mem_span _ hL _
      (nomeLogPair_linearIndependent (τ i))
    intro j
    fin_cases j
    · exact hθ
    · exact hspan i
  · intro i j hij a b c d hcd
    apply no_bilinear_period_relation_of_log_independence _ hcd
    apply algebraicIndependent_of_linearIndependent_mem_span _ hL _
      (logTuple_linearIndependent (hind hij))
    intro t
    fin_cases t
    · exact hθ
    · exact hspan i
    · exact hspan j

/-- Once the comparison argument has supplied the lower bound for its period
graph point, the graph's coordinate field yields the joint modular jets. -/
theorem independent_log_jets_of_period_graph_trdeg {ι κ : Type} [Fintype ι] [Finite κ]
    (L : ι → ℂ) (τ : κ → ℍ)
    (hspan : ∀ i, theta * (τ i : ℂ) ∈ Submodule.span ℚ (Set.range (Option.elim' theta L)))
    (hlower : Cardinal.mk (Option (ι ⊕ (κ × Fin 3))) ≤
      Algebra.trdeg ComplexAlgebraicNumbers
        (IntermediateField.adjoin ComplexAlgebraicNumbers
          (Set.range (ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i)))))) :
    AlgebraicIndependent ComplexAlgebraicNumbers
      (Option.elim' theta (Sum.elim L (fun im : κ × Fin 3 => modularJet (nome (τ im.1)) im.2))) := by
  have hcoeff (i : κ) : ∃ c : Option ι → ℚ,
      ∑ j, (c j : ℂ) * Option.elim' theta L j = theta * (τ i : ℂ) := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hspan i)
    simp only [Algebra.smul_def] at hc
    change ∑ j, (c j : ℂ) * Option.elim' theta L j = theta * (τ i : ℂ) at hc
    exact ⟨c, hc⟩
  choose c hc using hcoeff
  rw [adjoin_ellipticPeriodGraphPoint_eq L τ c hc] at hlower
  let y := Option.elim' theta (Sum.elim L
    (fun im : κ × Fin 3 => ellipticGeometricTriple (τ im.1) im.2))
  let k := ComplexAlgebraicNumbers
  let H := IntermediateField.adjoin k (Set.range y)
  have hupper : Algebra.trdeg k H ≤ Cardinal.mk (Option (ι ⊕ (κ × Fin 3))) := by
    change Algebra.trdeg k (IntermediateField.adjoin k (Set.range y)) ≤ _
    rw [← trdeg_ordinary_locus y]
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id] using
      trdeg_le_of_surjective (Ideal.Quotient.mkₐ k (relationIdeal (R := k) y))
        Ideal.Quotient.mk_surjective
  apply independent_log_jets_of_ellipticGeometry
  exact (independent_iff_trdeg_adjoin_range y).mpr (hupper.antisymm hlower)

end Bertrand325
