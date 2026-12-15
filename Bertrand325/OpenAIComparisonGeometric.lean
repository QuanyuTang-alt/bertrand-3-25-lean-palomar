module

public import Bertrand325.GeometricCoframes
public import Bertrand325.FixedComparison
public import Bertrand325.ComparisonScale
public import Bertrand325.ComparisonPolynomialReadout

@[expose] public noncomputable section

namespace Bertrand325

open Matrix Set Filter AlgebraicGeometry MvPolynomial
open scoped Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open PeriodBounds MarkedSystems GeometricFamilies

local notation "ℚbar" => algebraicClosure ℚ ℂ

abbrev FullComparisonIndex (β n : Type) := β ⊕ ((n × n) ⊕ (n × n))

def comparisonBaseIndex {β n : Type} : β → FullComparisonIndex β n := Sum.inl

def comparisonFrameIndex {β n : Type} : n → n → FullComparisonIndex β n :=
  fun i j => .inr (.inl (i, j))

variable {H : Hall} {β n : Type}
  [Fintype β] [Fintype n] [DecidableEq n]

/-- An affine frame chart for a genuine marked geometric panel after passage
to level, including the additional Tate line. The affine coordinates generate
the coordinate ring. The holomorphic comparison extends to the displayed
coordinates and agrees there with the actual Betti-to-de Rham comparison. -/
structure GeometricComparisonChart (P : CohomologyFrameData H n) where
  coord : β → H.A
  generates : Algebra.adjoin H.E (Set.range coord) = ⊤
  domain : Set (β → ℂ)
  domainOpen : ∃ U : Set (β → ℂ), IsOpen U ∧
    domain = U ∩ Set.range (fun pt : H.Pt => fun j => pt (coord j))
  mark : domain → H.Mark
  continuous_mark : Continuous mark
  base_eq (x : domain) (j : β) : H.loc (mark x) (coord j) = x.1 j
  comparison : (β → ℂ) → GL (n ⊕ Unit) ℂ
  comparison_eq (x : domain) :
    comparison x.1 = (P.sum (CohomologyFrameData.tate H 1)).comparison (mark x)
  analytic_comparison (x : domain) :
    AnalyticAt ℂ (fun y i j => (comparison y).val i j) x.1

namespace GeometricComparisonChart

variable {P : CohomologyFrameData H n} (C : GeometricComparisonChart (β := β) P)

def framedPoint (x : C.domain) : FullComparisonIndex β (n ⊕ Unit) → ℂ :=
  Sum.elim x.1 (Sum.elim (fun ij => (C.comparison x.1).val ij.1 ij.2)
    (fun ij => ((C.comparison x.1)⁻¹).val ij.1 ij.2))

def graph : Set (FullComparisonIndex β (n ⊕ Unit) → ℂ) := Set.range C.framedPoint

/-- On a fixed marking chart each base point has a unique comparison
frame. A finite set of base coordinates therefore gives a finite graph fiber. -/
theorem finite_graph_subset_of_finite_base
    {S : Set (FullComparisonIndex β (n ⊕ Unit) → ℂ)} (hS : S ⊆ C.graph)
    {B : Set (β → ℂ)} (hB : B.Finite)
    (hbase : Set.MapsTo (comparisonCoordinateProjection comparisonBaseIndex) S B) :
    S.Finite := by
  have hf : ((fun x : C.domain => x.1) ⁻¹' B).Finite :=
    hB.preimage (Subtype.val_injective.injOn)
  refine (hf.image C.framedPoint).subset ?_
  intro y hy
  obtain ⟨x, rfl⟩ := hS hy
  exact ⟨x, hbase hy, rfl⟩

open Classical in
def hodge (x : β → ℂ) : MHS (n ⊕ Unit) :=
  if h : x ∈ C.domain then (P.sum (CohomologyFrameData.tate H 1)).fiber (C.mark ⟨x, h⟩)
    else (P.sum (CohomologyFrameData.tate H 1)).fiber H.zero

end GeometricComparisonChart

namespace GeometricComparisonChart

variable {P : CohomologyFrameData H n} (C : GeometricComparisonChart (β := β) P)

/-- The lifting assertion at a standard framed point and precision one. -/
def Lifting (x : C.domain) : Prop :=
  let q := C.framedPoint x
  let u := fun j : ℕ => (j : ℝ)
  let L := (comparisonScale : Filter ℕ)
  comparisonModerate L u (fun _ => q) →
    ∃ t, negligibleAtOne L u (fun j => dist (t j) q) ∧
      (∀ᶠ j in L, t j ∈ C.graph) ∧ comparisonHasGap L u t

/-- The submersion assertion at a standard representative with gap. -/
def Submersion (x : C.domain) : Prop :=
  let q := C.framedPoint x
  let u := fun j : ℕ => (j : ℝ)
  let L := (comparisonScale : Filter ℕ)
  comparisonHasGap L u (fun _ => q) →
    comparisonHasGap L u (fun _ => x.1) →
    (fixedComparisonDifferential comparisonBaseIndex comparisonFrameIndex
      C.comparison q).range =
      ordinarySubgroupTangent (germGenericMT C.hodge
        (OrdinaryComplexLocus ℚbar x.1) x.1 Set.univ)

end GeometricComparisonChart

/-- Lifting and submersion from Theorem 7.6(ii), restricted to standard graph
points in setting U at precision one. At a constant representative with gap,
the tangent is that of the ordinary algebraic locus, since its finite
ordinary generators also generate the exact low relation ideal. -/
def OpenAIComparison76iiGeometric : Prop :=
  ∀ {H : Hall} {β n : Type}
    [Fintype β] [Fintype n] [DecidableEq n] (P : CohomologyFrameData H n),
    UnitGeometricCoframe comparisonDyadicPrime H P →
    ∀ (C : GeometricComparisonChart (β := β) P) (x : C.domain),
      C.Lifting x ∧ C.Submersion x

set_option maxHeartbeats 3000000 in
/-- Isolated graph comparison with the two comparison clauses specialized
to the displayed finite-dimensional chart. -/
theorem GeometricComparisonChart.trdeg_of_conditions
    {P : CohomologyFrameData H n} (C : GeometricComparisonChart (β := β) P)
    (x : C.domain) (hL : C.Lifting x) (hSub : C.Submersion x)
    {I : Type} (E : I → MvPolynomial (FullComparisonIndex β (n ⊕ Unit)) ℚbar) (s : Finset I)
    (hEq : ∀ i ∈ s, aeval (C.framedPoint x) (E i) = 0)
    (hIso : ∀ᶠ w in 𝓝 (C.framedPoint x), w ∈ C.graph →
      (∀ i ∈ s, aeval w (E i) = 0) → w = C.framedPoint x) :
    zdim ((C.hodge x.1).mt : Set (GL (n ⊕ Unit) ℂ)) ≤
      (Algebra.trdeg ℚbar (IntermediateField.adjoin ℚbar (Set.range (C.framedPoint x)))).toNat := by
  let B : β → FullComparisonIndex β (n ⊕ Unit) := Sum.inl
  let J : (n ⊕ Unit) → (n ⊕ Unit) → FullComparisonIndex β (n ⊕ Unit) := comparisonFrameIndex
  have hB : Function.Injective B := Sum.inl_injective
  have hq : (C.framedPoint x) ∘ B = x.1 := rfl
  have hTd := @fixedComparison_trdeg_of_lifting_and_submersion
    (FullComparisonIndex β (n ⊕ Unit)) β (n ⊕ Unit) I ℕ _ _ _ _
    comparisonScale (fun j : ℕ => (j : ℝ)) comparisonScale_infinite B hB J
    C.comparison C.hodge Set.univ (C.framedPoint x) C.graph E s hEq hIso hL
  rw [hq] at hTd
  exact hTd hSub

/-- The isolated graph lemma for a geometrically presented panel. -/
theorem GeometricComparisonChart.trdeg_of_isolated
    {P : CohomologyFrameData H n} (C : GeometricComparisonChart (β := β) P)
    (hPG : UnitGeometricCoframe comparisonDyadicPrime H P)
    (hOAI : OpenAIComparison76iiGeometric) (x : C.domain)
    {I : Type} (E : I → MvPolynomial (FullComparisonIndex β (n ⊕ Unit)) ℚbar) (s : Finset I)
    (hEq : ∀ i ∈ s, aeval (C.framedPoint x) (E i) = 0)
    (hIso : ∀ᶠ w in 𝓝 (C.framedPoint x), w ∈ C.graph →
      (∀ i ∈ s, aeval w (E i) = 0) → w = C.framedPoint x) :
    zdim ((C.hodge x.1).mt : Set (GL (n ⊕ Unit) ℂ)) ≤
      (Algebra.trdeg ℚbar (IntermediateField.adjoin ℚbar (Set.range (C.framedPoint x)))).toNat := by
  have h : C.Lifting x ∧ C.Submersion x := hOAI P hPG C x
  exact C.trdeg_of_conditions x h.1 h.2 E s hEq hIso

/-- Comparison bounds the smaller frame field when the redundant chart
coordinates are algebraic and the projected isolating equations have
locally singleton fibers over their solution. -/
theorem GeometricComparisonChart.trdeg_of_projected_isolation
    {P : CohomologyFrameData H n} (C : GeometricComparisonChart (β := β) P) (hPG : UnitGeometricCoframe comparisonDyadicPrime H P)
    (hOAI : OpenAIComparison76iiGeometric) (x : C.domain) {I J : Type}
    (project : J → FullComparisonIndex β (n ⊕ Unit))
    (G : Set (J → ℂ)) (E : I → MvPolynomial J ℚbar) (s : Finset I)
    (hMap : Set.MapsTo (comparisonCoordinateProjection project) C.graph G)
    (hFiber : (C.graph ∩ {w | comparisonCoordinateProjection project w =
      comparisonCoordinateProjection project (C.framedPoint x)}).Finite)
    (hEq : ∀ i ∈ s, aeval (comparisonCoordinateProjection project (C.framedPoint x)) (E i) = 0)
    (hIso : ∀ᶠ w in 𝓝 (comparisonCoordinateProjection project (C.framedPoint x)),
      w ∈ G → (∀ i ∈ s, aeval w (E i) = 0) →
      w = comparisonCoordinateProjection project (C.framedPoint x))
    (hAlgebraic : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚbar
      (Set.range (comparisonCoordinateProjection project (C.framedPoint x))))
      (C.framedPoint x j)) :
    zdim ((C.hodge x.1).mt : Set (GL (n ⊕ Unit) ℂ)) ≤
      (Algebra.trdeg ℚbar (IntermediateField.adjoin ℚbar
        (Set.range (comparisonCoordinateProjection project (C.framedPoint x))))).toNat := by
  have hlocal := comparisonChartProjection_localSingleton project C.graph (C.framedPoint x) hFiber
  have hi := comparisonIsolation_of_chartProjection project E s hMap hlocal hIso
  have he (i : I) (hi : i ∈ s) :
      aeval (C.framedPoint x) (rename project (E i)) = 0 := by
    simpa only [aeval_rename, comparisonCoordinateProjection] using hEq i hi
  have h := C.trdeg_of_isolated hPG hOAI x (fun i => rename project (E i)) s he hi
  rwa [trdeg_adjoin_comparisonProjection project (C.framedPoint x) hAlgebraic] at h

end Bertrand325
