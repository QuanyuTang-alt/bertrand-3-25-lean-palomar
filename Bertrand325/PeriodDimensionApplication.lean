module

public import Bertrand325.EllipticPeriodReduction
public import Bertrand325.EllipticKummerComparisonMHS
public import Bertrand325.ComparisonChartProjection
import Mathlib.SetTheory.Cardinal.ToNat

@[expose] public noncomputable section

namespace Bertrand325

open Matrix OAI.NumberTheory.Transcendence.Groups
open scoped UpperHalfPlane

/-- A lower bound by the actual Mumford–Tate group of the framed point is
enough for all the elliptic jet and logarithm coordinates to be independent. -/
theorem joint_independence_of_periodGroup_bound {ι : Type}
    [Fintype ι] [DecidableEq ι] {n : ℕ} (τ : Fin (n + 1) → ℍ) (L : ι → ℂ)
    (hS : LogarithmicIndependence)
    (hτ : ∀ i, IsAlgebraic ℚ (nome (τ i)))
    (hind : Pairwise (fun i j => ¬ MultiplicativelyDependent (nome (τ i)) (nome (τ j))))
    (hL : LinearIndependent ℚ (Option.elim' theta L))
    (hspan : ∀ i, theta * (τ i : ℂ) ∈ Submodule.span ℚ (Set.range (Option.elim' theta L)))
    (hgroup : zdim
      ((ellipticKummerTateComputedSys τ L).mt id :
        Set (GL (ellipticKummerSumIndex ι (n + 1) ⊕ Option Empty) ℂ)) ≤
      (Algebra.trdeg ComplexAlgebraicNumbers
        (IntermediateField.adjoin ComplexAlgebraicNumbers
          (Set.range (ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i)))))).toNat) :
    AlgebraicIndependent ComplexAlgebraicNumbers
      (Option.elim' theta (Sum.elim L
        (fun im : Fin (n + 1) × Fin 3 => modularJet (nome (τ im.1)) im.2))) := by
  obtain ⟨ht, hno⟩ := period_exclusions_of_logarithmicIndependence τ hS hτ hind
  rw [ellipticKummerTateComputedSys_mt_zdim τ L ht hno hL] at hgroup
  let D := Algebra.trdeg ComplexAlgebraicNumbers
    (IntermediateField.adjoin ComplexAlgebraicNumbers
      (Set.range (ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i)))))
  change 1 + Fintype.card ι + 3 * (n + 1) ≤ D.toNat at hgroup
  have hfinite : D < Cardinal.aleph0 := (Cardinal.toNat_pos.mp (by omega)).2
  apply independent_log_jets_of_period_graph_trdeg L τ hspan
  change Cardinal.mk (Option (ι ⊕ (Fin (n + 1) × Fin 3))) ≤ D
  rw [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, ← Cardinal.cast_toNat_of_lt_aleph0 hfinite]
  exact_mod_cast (show Fintype.card ι + (n + 1) * 3 + 1 ≤ D.toNat by omega)

/-- The same conclusion after extending the frame chart by coordinates
algebraic over the projected point, such as finite-level coordinates. -/
theorem joint_independence_of_full_chartGroup_bound {ι J : Type}
    [Fintype ι] [DecidableEq ι] {n : ℕ} (τ : Fin (n + 1) → ℍ) (L : ι → ℂ)
    (hS : LogarithmicIndependence)
    (hτ : ∀ i, IsAlgebraic ℚ (nome (τ i)))
    (hind : Pairwise (fun i j => ¬ MultiplicativelyDependent (nome (τ i)) (nome (τ j))))
    (hL : LinearIndependent ℚ (Option.elim' theta L))
    (hspan : ∀ i, theta * (τ i : ℂ) ∈ Submodule.span ℚ (Set.range (Option.elim' theta L)))
    (q : J → ℂ) (project : EllipticPeriodGraphIndex ι (Fin (n + 1)) → J)
    (hproj : comparisonCoordinateProjection project q =
      ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i)))
    (halg : ∀ j, IsAlgebraic
      (IntermediateField.adjoin ComplexAlgebraicNumbers
        (Set.range (comparisonCoordinateProjection project q))) (q j))
    (hgroup : zdim ((ellipticKummerTateMHS τ L).mt :
        Set (GL (ellipticKummerSumIndex ι (n + 1) ⊕ Option Empty) ℂ)) ≤
      (Algebra.trdeg ComplexAlgebraicNumbers
        (IntermediateField.adjoin ComplexAlgebraicNumbers (Set.range q))).toNat) :
    AlgebraicIndependent ComplexAlgebraicNumbers
      (Option.elim' theta (Sum.elim L
        (fun im : Fin (n + 1) × Fin 3 => modularJet (nome (τ im.1)) im.2))) := by
  apply joint_independence_of_periodGroup_bound τ L hS hτ hind hL hspan
  rw [(ellipticKummerTateComputedSys_hasMHS τ L).mt_eq]
  rw [trdeg_adjoin_comparisonProjection project q halg, hproj] at hgroup
  exact hgroup

end Bertrand325
