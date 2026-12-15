module

public import Bertrand325.OpenAIComparisonGeometric
public import Bertrand325.ComparisonMainAssembly

@[expose] public noncomputable section

namespace Bertrand325

open Matrix Filter MvPolynomial
open scoped UpperHalfPlane Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open PeriodBounds MarkedSystems

local notation "ℚbar" => algebraicClosure ℚ ℂ

variable {l : Nat.Primes} {H : Hall} {β m : Type}
  [Fintype β] [Fintype m] [DecidableEq m] {P : CohomologyFrameData H m}

/-- After identifying the geometric comparison chart and its normalized
period coordinates, the assumed Theorem 7.6(ii) gives precisely the
period-field bound used in the two target results. -/
theorem periodGroup_bound_of_comparisonChart {r k : ℕ}
    (τ : Fin (k + 1) → ℍ) (L : Fin r → ℂ)
    (hspan : ∀ i, theta * (τ i : ℂ) ∈ Submodule.span ℚ (Set.range (Option.elim' theta L)))
    (hOAI : OpenAIComparison76iiGeometric) (C : GeometricComparisonChart (β := β) P)
    (hPG : UnitGeometricCoframe comparisonDyadicPrime H P) (x : C.domain)
    (project : EllipticPeriodGraphIndex (Fin r) (Fin (k + 1)) →
      FullComparisonIndex β (m ⊕ Unit))
    (hPoint : comparisonCoordinateProjection project (C.framedPoint x) =
      ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i)))
    (hGraph : Set.MapsTo (comparisonCoordinateProjection project) C.graph
      (Set.range (ellipticPeriodGraphPoint L (κ := Fin (k + 1)))))
    (hFiber : (C.graph ∩ {w | comparisonCoordinateProjection project w =
      comparisonCoordinateProjection project (C.framedPoint x)}).Finite)
    (hAlgebraic : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚbar
      (Set.range (comparisonCoordinateProjection project (C.framedPoint x))))
      (C.framedPoint x j))
    (hMT : zdim ((ellipticKummerTateComputedSys τ L).mt id :
        Set (GL (ellipticKummerSumIndex (Fin r) (k + 1) ⊕ Option Empty) ℂ)) ≤
      zdim ((C.hodge x.1).mt : Set (GL (m ⊕ Unit) ℂ))) :
    zdim ((ellipticKummerTateComputedSys τ L).mt id :
      Set (GL (ellipticKummerSumIndex (Fin r) (k + 1) ⊕ Option Empty) ℂ)) ≤
      (Algebra.trdeg ℚbar (IntermediateField.adjoin ℚbar
        (Set.range (ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i)))))).toNat := by
  classical
  have hcoeff (i : Fin (k + 1)) : ∃ c : Option (Fin r) → ℚ,
      ∑ j, (c j : ℂ) * Option.elim' theta L j = theta * (τ i : ℂ) := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hspan i)
    simp only [Algebra.smul_def] at hc
    exact ⟨c, hc⟩
  choose c hc using hcoeff
  let E := fun e : Fin (k + 1) × Bool =>
    map (algebraMap ℚ ℚbar) (ellipticPeriodEquations c e)
  have hEval (z : EllipticPeriodGraphIndex (Fin r) (Fin (k + 1)) → ℂ)
      (e : Fin (k + 1) × Bool) :
      aeval z (E e) = aeval z (ellipticPeriodEquations c e) := by
    simp only [E, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_map, ← IsScalarTower.algebraMap_eq]
  obtain ⟨hEq, hIso⟩ := ellipticPeriodGraphPoint_isolated L τ c hc
  have hEq' : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1) × Bool)),
      aeval (comparisonCoordinateProjection project (C.framedPoint x)) (E i) = 0 := by
    intro i _
    rw [hPoint, hEval]
    exact hEq i
  have hIso' : ∀ᶠ w in 𝓝 (comparisonCoordinateProjection project (C.framedPoint x)),
      w ∈ Set.range (ellipticPeriodGraphPoint L (κ := Fin (k + 1))) →
      (∀ i ∈ (Finset.univ : Finset (Fin (k + 1) × Bool)), aeval w (E i) = 0) →
      w = comparisonCoordinateProjection project (C.framedPoint x) := by
    rw [hPoint]
    filter_upwards [hIso] with w h
    intro hw he
    exact h hw (fun i => (hEval w i).symm.trans (he i (Finset.mem_univ i)))
  have h := C.trdeg_of_projected_isolation hPG hOAI x project _ E Finset.univ
    hGraph hFiber hEq' hIso' hAlgebraic
  rw [hPoint] at h
  exact hMT.trans h

end Bertrand325
