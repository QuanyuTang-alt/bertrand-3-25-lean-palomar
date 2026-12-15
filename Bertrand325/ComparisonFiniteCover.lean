module

public import Bertrand325.ComparisonChartProjection
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi

@[expose] public noncomputable section

namespace Bertrand325

open Filter Polynomial
open scoped Topology

/-- Evaluation of any coordinate on a finite algebra is algebraic over a
field containing the base coordinates. -/
theorem finiteCoverCoordinate_isAlgebraic {R A F : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [Module.Finite R A] [Field F] [Algebra F ℂ]
    (base : R →+* F) (point : A →+* ℂ)
    (h : point.comp (algebraMap R A) = (algebraMap F ℂ).comp base) (x : A) :
    IsAlgebraic F (point x) := by
  obtain ⟨P, hm, hP⟩ := IsIntegral.of_finite (R := R) x
  have hP' : P.eval₂ (algebraMap R A) x = 0 := hP
  refine ⟨P.map base, (hm.map base).ne_zero, ?_⟩
  change (P.map base).eval₂ (algebraMap F ℂ) (point x) = 0
  rw [eval₂_map, ← h, ← hom_eval₂, hP', map_zero]

/-- A finite fiber has a unique point locally around any specified point of
that fiber. This gives the local singleton condition for refined charts. -/
theorem comparisonChartProjection_localSingleton {ι κ : Type}
    (f : ι → κ) (H : Set (κ → ℂ)) (q : κ → ℂ)
    (h : (H ∩ {w | comparisonCoordinateProjection f w =
      comparisonCoordinateProjection f q}).Finite) :
    ∀ᶠ w in 𝓝 q, w ∈ H →
      comparisonCoordinateProjection f w = comparisonCoordinateProjection f q → w = q := by
  let S := (H ∩ {w | comparisonCoordinateProjection f w =
      comparisonCoordinateProjection f q}) \ {q}
  have hS : IsClosed S := h.sdiff.isClosed
  have hq : q ∈ Sᶜ := by simp [S]
  filter_upwards [hS.isOpen_compl.mem_nhds hq] with w hw
  intro hH hproj
  by_contra hwq
  exact hw ⟨⟨hH, hproj⟩, hwq⟩

/-- A fixed fiber is finite when every coordinate satisfies a nonzero
one-variable polynomial after specializing the base coordinates. -/
theorem comparisonChartProjection_finite_of_rootConstraints {ι κ : Type} [Finite κ]
    (f : ι → κ) (H : Set (κ → ℂ)) (q : κ → ℂ) (P : κ → ℂ[X])
    (hP : ∀ j, P j ≠ 0)
    (h : ∀ w ∈ H, comparisonCoordinateProjection f w = comparisonCoordinateProjection f q →
      ∀ j, (P j).IsRoot (w j)) :
    (H ∩ {w | comparisonCoordinateProjection f w = comparisonCoordinateProjection f q}).Finite := by
  apply (Set.Finite.pi' (fun j => Polynomial.finite_setOfPred_isRoot (hP j))).subset
  intro w hw j
  exact h w hw.1 hw.2 j

end Bertrand325
