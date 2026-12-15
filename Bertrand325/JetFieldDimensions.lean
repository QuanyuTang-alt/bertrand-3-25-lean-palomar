module
public import Bertrand325.JetIndependence
public import Bertrand325.ModularPolynomials
public import Bertrand325.Dimension
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped UpperHalfPlane
namespace Bertrand325

/-- Adjoining the same representative jets twice is unnecessary; adjoining
all original jets only adds an algebraic extension. This is the field-theoretic
step, and does not claim that the representative tuple is independent. -/
theorem trdeg_all_jets_adjoin_of_representatives {ι κ : Type} [Finite ι]
    (τ : ι → ℍ) (s : κ → ι) (rep : ι → κ) (T : Set ℂ)
    (ht : ∀ i, Transcendental ℚ (j (τ (s i))))
    (hd : ∀ i, MultiplicativelyDependent (nome (τ (s (rep i)))) (nome (τ i))) :
    let k := ComplexAlgebraicNumbers
    let A := Set.range (fun im : ι × Fin 3 => modularJet (nome (τ im.1)) im.2)
    let R := Set.range (fun im : κ × Fin 3 => modularJet (nome (τ (s im.1))) im.2)
    Algebra.trdeg k (IntermediateField.adjoin k (T ∪ A)) =
      Algebra.trdeg k (IntermediateField.adjoin k (T ∪ R)) := by
  dsimp only
  let k := ComplexAlgebraicNumbers
  let A := Set.range (fun im : ι × Fin 3 => modularJet (nome (τ im.1)) im.2)
  let R := Set.range (fun im : κ × Fin 3 => modularJet (nome (τ (s im.1))) im.2)
  let H := IntermediateField.adjoin k (T ∪ R)
  let E := IntermediateField.adjoin H A
  have hrep (i : ι) (m : Fin 3) : modularJet (nome (τ (s (rep i)))) m ∈ H.toSubfield :=
    IntermediateField.mem_adjoin_of_mem k (Or.inr ⟨(rep i, m), rfl⟩)
  have hf := finite_family_transfer_of_dependent τ (s ∘ rep) H.toSubfield hrep
    (fun i => ht (rep i)) hd
  have ha : Algebra.IsAlgebraic H E := by
    letI : FiniteDimensional H E := by
      change FiniteDimensional H.toSubfield (IntermediateField.adjoin H.toSubfield A)
      rw [hf.1]
      exact hf.2
    exact Algebra.IsAlgebraic.of_finite H E
  letI : Algebra.IsAlgebraic H E := ha
  have he : E.restrictScalars k = IntermediateField.adjoin k (T ∪ A) := by
    have hR : R ⊆ A := by
      rintro _ ⟨⟨i,m⟩, rfl⟩
      exact ⟨(s i,m), rfl⟩
    have hU : (T ∪ R) ∪ A = T ∪ A := by
      rw [Set.union_assoc, Set.union_eq_right.mpr hR]
    change (IntermediateField.adjoin (IntermediateField.adjoin k (T ∪ R)) A).restrictScalars k = _
    rw [IntermediateField.adjoin_adjoin_left, hU]
  letI : FaithfulSMul k H := (faithfulSMul_iff_algebraMap_injective k H).mpr (algebraMap k H).injective
  letI : FaithfulSMul H E := (faithfulSMul_iff_algebraMap_injective H E).mpr (algebraMap H E).injective
  have hdeg := trdeg_add_eq k H (A := E)
  rw [trdeg_eq_zero (R := H) (A := E), add_zero] at hdeg
  change Algebra.trdeg k (IntermediateField.adjoin k (T ∪ A)) = Algebra.trdeg k H
  rw [← he]
  exact hdeg.symm

/-- Once the comparison argument has established joint independence, all
three transcendence-degree formulas follow for the actual modular values and
logarithm field. This is a downstream lemma, not the comparison argument. -/
theorem jet_field_dimensions_of_joint_independence {ι κ : Type} [Finite ι] [Fintype κ]
    {r : ℕ} (L : Fin (r + 1) → ℂ) (τ : ι → ℍ) (s : κ → ι) (rep : ι → κ)
    (hd : ∀ i, MultiplicativelyDependent (nome (τ (s (rep i)))) (nome (τ i)))
    (hi : AlgebraicIndependent ComplexAlgebraicNumbers
      (Sum.elim L (fun im : κ × Fin 3 => modularJet (nome (τ (s im.1))) im.2))) :
    let k := ComplexAlgebraicNumbers
    let A := Set.range (fun im : ι × Fin 3 => modularJet (nome (τ im.1)) im.2)
    let F := IntermediateField.adjoin k (Set.range L)
    let K := IntermediateField.adjoin k A
    Algebra.trdeg k K = ((3 * Fintype.card κ : ℕ) : Cardinal) ∧
    Algebra.trdeg k (F ⊔ K : IntermediateField k ℂ) =
      ((r + 1 + 3 * Fintype.card κ : ℕ) : Cardinal) ∧
    Algebra.trdeg F (IntermediateField.adjoin F A) = ((3 * Fintype.card κ : ℕ) : Cardinal) := by
  dsimp only
  let k := ComplexAlgebraicNumbers
  let J := fun im : κ × Fin 3 => modularJet (nome (τ (s im.1))) im.2
  let A := Set.range (fun im : ι × Fin 3 => modularJet (nome (τ im.1)) im.2)
  let F := IntermediateField.adjoin k (Set.range L)
  let K := IntermediateField.adjoin k A
  let E := IntermediateField.adjoin F A
  have hJ : AlgebraicIndependent k J := hi.comp Sum.inr Sum.inr_injective
  have hL : AlgebraicIndependent k L := hi.comp Sum.inl Sum.inl_injective
  have ht (i : κ) : Transcendental ℚ (j (τ (s i))) := by
    rw [← J_nome]
    exact (hJ.transcendental (i, 0)).of_tower_top ℚ
  have dF : Algebra.trdeg k F = ((r + 1 : ℕ) : Cardinal) := by
    simpa using (independent_iff_trdeg_adjoin_range L).mp hL
  have dK : Algebra.trdeg k K = ((3 * Fintype.card κ : ℕ) : Cardinal) := by
    have h := trdeg_all_jets_adjoin_of_representatives τ s rep ∅ ht hd
    let d : Set ℂ → Cardinal := fun S => Algebra.trdeg k (IntermediateField.adjoin k S)
    change d (∅ ∪ A) = d (∅ ∪ Set.range J) at h
    rw [Set.empty_union, Set.empty_union] at h
    exact h.trans (by simpa [d, Cardinal.mk_prod, mul_comm] using (independent_iff_trdeg_adjoin_range J).mp hJ)
  have hrange : Set.range (Sum.elim L J) = Set.range L ∪ Set.range J := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have dE : Algebra.trdeg k (IntermediateField.adjoin k (Set.range L ∪ A)) =
      ((r + 1 + 3 * Fintype.card κ : ℕ) : Cardinal) := by
    refine (trdeg_all_jets_adjoin_of_representatives τ s rep (Set.range L) ht hd).trans ?_
    change Algebra.trdeg k (IntermediateField.adjoin k (Set.range L ∪ Set.range J)) = _
    rw [← hrange]
    simpa [Cardinal.mk_sum, Cardinal.mk_prod, mul_comm] using
      (independent_iff_trdeg_adjoin_range (Sum.elim L J)).mp hi
  have he : E.restrictScalars k = IntermediateField.adjoin k (Set.range L ∪ A) :=
    IntermediateField.adjoin_adjoin_left k (Set.range L) A
  have dE' : Algebra.trdeg k E = ((r + 1 + 3 * Fintype.card κ : ℕ) : Cardinal) := by
    change Algebra.trdeg k (E.restrictScalars k) = _
    rw [he]
    exact dE
  change Algebra.trdeg k K = _ ∧ Algebra.trdeg k (F ⊔ K : IntermediateField k ℂ) = _ ∧
    Algebra.trdeg F E = _
  refine ⟨dK, ?_, relative_trdeg_of_joint (R := k) (F := F) (E := E) dF dE'⟩
  rw [← IntermediateField.adjoin_union]
  exact dE

end Bertrand325
