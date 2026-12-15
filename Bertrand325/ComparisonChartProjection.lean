module

public import Bertrand325.ComparisonLocus
public import Bertrand325.ResidueIsolation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public noncomputable section

namespace Bertrand325

open Filter MvPolynomial
open scoped Topology

/-- A fixed inclusion of coordinate labels projects one affine tuple to another. -/
def comparisonCoordinateProjection {ι κ : Type} (f : ι → κ) (q : κ → ℂ) :
    ι → ℂ := q ∘ f

theorem continuous_comparisonCoordinateProjection {ι κ : Type} (f : ι → κ) :
    Continuous (comparisonCoordinateProjection f) :=
  continuous_pi fun i => continuous_apply (f i)

/-- Polynomial isolation survives a refinement of the chart if its graph projects
to the original graph and has a single point over the specified tuple locally. -/
theorem comparisonIsolation_of_chartProjection {K ι κ E : Type}
    [Field K] [Algebra K ℂ] (f : ι → κ) {G : Set (ι → ℂ)} {H : Set (κ → ℂ)}
    {q : κ → ℂ} (P : E → MvPolynomial ι K) (s : Finset E)
    (hmap : Set.MapsTo (comparisonCoordinateProjection f) H G)
    (hlocal : ∀ᶠ w in 𝓝 q, w ∈ H →
      comparisonCoordinateProjection f w = comparisonCoordinateProjection f q → w = q)
    (hiso : ∀ᶠ z in 𝓝 (comparisonCoordinateProjection f q), z ∈ G →
      (∀ i ∈ s, aeval z (P i) = 0) → z = comparisonCoordinateProjection f q) :
    ∀ᶠ w in 𝓝 q, w ∈ H →
      (∀ i ∈ s, aeval w (rename f (P i)) = 0) → w = q := by
  have hiso' := (continuous_comparisonCoordinateProjection f).continuousAt.eventually hiso
  filter_upwards [hlocal, hiso'] with w hlocal hiso' hw heq
  apply hlocal hw
  apply hiso' (hmap hw)
  intro i hi
  simpa only [aeval_rename, comparisonCoordinateProjection] using heq i hi

/-- Extra chart coordinates algebraic over the projected coordinate field
preserve transcendence degree. In particular this applies to finite level covers
and to inverse coordinates. -/
theorem trdeg_adjoin_comparisonProjection {K ι κ : Type} [Field K] [Algebra K ℂ]
    (f : ι → κ) (q : κ → ℂ)
    (h : ∀ i, IsAlgebraic
      (IntermediateField.adjoin K (Set.range (comparisonCoordinateProjection f q))) (q i)) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range q)) =
      Algebra.trdeg K
        (IntermediateField.adjoin K (Set.range (comparisonCoordinateProjection f q))) := by
  let F := IntermediateField.adjoin K (Set.range (comparisonCoordinateProjection f q))
  let E := IntermediateField.adjoin K (Set.range q)
  have hFE : F ≤ E := IntermediateField.adjoin.mono _ _ _ (Set.range_comp_subset_range _ _)
  have halg : Algebra.IsAlgebraic F (IntermediateField.extendScalars (F := F) (E := E) hFE) := by
    change Algebra.IsAlgebraic F (IntermediateField.extendScalars hFE)
    rw [IntermediateField.extendScalars_adjoin hFE]
    apply IntermediateField.isAlgebraic_adjoin
    rintro _ ⟨i, rfl⟩
    exact (h i).isIntegral
  letI : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
  letI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' rfl
  have htr : Algebra.trdeg F E = 0 := @trdeg_eq_zero F E _ _ _ halg
  change Algebra.trdeg K E = Algebra.trdeg K F
  simpa only [htr, add_zero] using (trdeg_add_eq K F (A := E)).symm

end Bertrand325
