module

public import Bertrand325.OpenAIComparisonGeometric
public import Bertrand325.LogBasisExtension
public import Bertrand325.ConstantHall
public import Bertrand325.FullComparisonField
public import Bertrand325.HodgeFrameTransport
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum
public import OAI.NumberTheory.Transcendence.Groups.RSys.Proj

@[expose] public noncomputable section

namespace Bertrand325

open Matrix Set MvPolynomial
open scoped Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The cohomological Kummer coframe is dual to the loop and path frame. -/
def kummerCohomologyData (H : Hall) (L : ι → ℂ) : CohomologyFrameData H (Option ι) where
  comparison _ := glDual (kummerComputedComparison L)
  fiber _ := (kummerComputedMHS L).dual

/-- Comparison on the spectrum of a number field, in a fixed coframe. -/
def constantComparisonChart
    (D : CohomologyFrameData (Hall.onField E) ι)
    (g : GL ι ℂ) (hg : ∀ s, D.comparison s = g) :
    GeometricComparisonChart (β := Empty) D where
  coord := Empty.elim
  generates := by
    apply top_unique
    intro y _
    exact (Algebra.adjoin E (Set.range (Empty.elim : Empty → E))).algebraMap_mem y
  domain := Set.univ
  domainOpen := by
    refine ⟨Set.univ, isOpen_univ, ?_⟩
    ext x
    simp only [Set.univ_inter, Set.mem_univ, true_iff]
    exact ⟨(Hall.onField E).a, Subsingleton.elim _ _⟩
  mark _ := (Hall.onField E).zero
  continuous_mark := continuous_const
  base_eq _ j := j.elim
  comparison _ := glSum (g, (CohomologyFrameData.tate (Hall.onField E) 1).comparison (Hall.onField E).zero)
  comparison_eq _ := by
    change glSum (g, _) = glSum (D.comparison (Hall.onField E).zero, _)
    rw [hg]
  analytic_comparison _ := analyticAt_const

theorem mt_zdim_sum_left_le {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (D : MHS n) (T : MHS m) :
    zdim (D.mt : Set (GL n ℂ)) ≤ zdim ((D.sum T).mt : Set (GL (n ⊕ m) ℂ)) := by
  rw [← MHS.sys_group, ← MHS.sys_group, MHS.sum_sys]
  let h := (D.sys.subquotient_sum_left T.sys).generatedBy
  have hd := h.regular_proj.zdim_range_le
  rw [h.surjective_proj.range_eq, zdim_univ_subtype, zdim_univ_subtype] at hd
  exact hd

theorem tateOne_comparison_val (H : Hall) (s : H.Mark) (i j : Unit) :
    ((CohomologyFrameData.tate H 1).comparison s).val i j = theta := by
  cases i
  cases j
  simp [CohomologyFrameData.tate, tatePeriodUnit, tatePeriod, theta]

/-- Point comparison on the joint Kummer system obtains independence
of the entire fixed basis of logarithms. -/
theorem kummer_log_algebraicIndependent (hOAI : OpenAIComparison76iiGeometric)
    (L : ι → ℂ) (hL : LinearIndependent ℚ (Option.elim' theta L))
    (hPG : ConstantCohomologyFrame comparisonDyadicPrime (kummerCohomologyData (Hall.onField E) L)) :
    AlgebraicIndependent ComplexAlgebraicNumbers (Option.elim' theta L) := by
  classical
  let H := Hall.onField E
  let P := kummerCohomologyData H L
  let C := constantComparisonChart P (glDual (kummerComputedComparison L)) (fun _ => rfl)
  let x : C.domain := ⟨Empty.elim, Set.mem_univ _⟩
  let q := C.framedPoint x
  let v := Option.elim' theta L
  let A := IntermediateField.adjoin ComplexAlgebraicNumbers (Set.range v)
  have ht : theta ∈ A := IntermediateField.subset_adjoin _ _ (Set.mem_range_self none)
  have hl (i : ι) : L i ∈ A := IntermediateField.subset_adjoin _ _ (Set.mem_range_self (some i))
  have hk := kummerBlock_entries_mem A.toSubfield L ht hl
  have hki := inverseMatrix_entries_mem A.toSubfield (kummerComputedComparison L) hk
  have hq₁ : ∀ i j, (C.comparison x.1).val i j ∈ A := by
    rintro (i | i) (j | j)
    · exact hki j i
    · exact A.zero_mem
    · exact A.zero_mem
    · change ((CohomologyFrameData.tate H 1).comparison H.zero).val i j ∈ A
      rw [tateOne_comparison_val]
      exact ht
  have hq₂ := inverseMatrix_entries_mem A.toSubfield (C.comparison x.1) hq₁
  have hf : IntermediateField.adjoin ComplexAlgebraicNumbers (Set.range q) = A := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨j, rfl⟩
      rcases j with j | (⟨i, j⟩ | ⟨i, j⟩)
      · exact j.elim
      · exact hq₁ i j
      · exact hq₂ i j
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨(i | i), rfl⟩
      · apply IntermediateField.subset_adjoin
        exact ⟨.inr (.inl (.inr (), .inr ())), tateOne_comparison_val H H.zero () ()⟩
      · apply IntermediateField.subset_adjoin
        exact ⟨.inr (.inr (.inl (some i), .inl none)), by
          change (kummerComputedComparison L).val none (some i) = L i
          rw [kummerComputedComparison, kummerAffine_matrix]⟩
  have hIso : ∀ᶠ w in 𝓝 q, w ∈ C.graph →
      (∀ i ∈ (∅ : Finset Empty), aeval w (Empty.elim i :
        MvPolynomial (FullComparisonIndex Empty (Option ι ⊕ Unit)) ComplexAlgebraicNumbers) = 0) →
      w = q := Filter.Eventually.of_forall fun w hw _ => by
    obtain ⟨y, rfl⟩ := hw
    congr
    exact Subsingleton.elim _ _
  have hbound := C.trdeg_of_isolated (UnitGeometricCoframe.constant hPG) hOAI x
    Empty.elim ∅ (fun i => i.elim) hIso
  have he : C.hodge x.1 = (kummerComputedMHS L).dual.sum ((CohomologyFrameData.tate H 1).fiber H.zero) := by
    rw [GeometricComparisonChart.hodge, dif_pos x.2]
    rfl
  rw [he, hf] at hbound
  have hdim := mt_zdim_sum_left_le (kummerComputedMHS L).dual ((CohomologyFrameData.tate H 1).fiber H.zero)
  rw [mt_zdim_of_dual, kummerComputedMHS_mt_zdim L hL] at hdim
  have hcard : 1 + Fintype.card ι ≤ (Algebra.trdeg ComplexAlgebraicNumbers A).toNat :=
    hdim.trans hbound
  have hfinite : Algebra.trdeg ComplexAlgebraicNumbers A < Cardinal.aleph0 :=
    (Cardinal.toNat_pos.mp (by omega)).2
  have hu : Algebra.trdeg ComplexAlgebraicNumbers A ≤ Cardinal.mk (Option ι) := by
    change Algebra.trdeg ComplexAlgebraicNumbers
      (IntermediateField.adjoin ComplexAlgebraicNumbers (Set.range v)) ≤ _
    rw [← trdeg_ordinary_locus v]
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id] using
      trdeg_le_of_surjective (Ideal.Quotient.mkₐ ComplexAlgebraicNumbers
        (relationIdeal (R := ComplexAlgebraicNumbers) v)) Ideal.Quotient.mk_surjective
  apply (independent_iff_trdeg_adjoin_range v).2
  apply hu.antisymm
  rw [Cardinal.mk_fintype, Fintype.card_option, ← Cardinal.cast_toNat_of_lt_aleph0 hfinite]
  exact_mod_cast (show Fintype.card ι + 1 ≤ (Algebra.trdeg ComplexAlgebraicNumbers A).toNat by omega)

end Bertrand325
