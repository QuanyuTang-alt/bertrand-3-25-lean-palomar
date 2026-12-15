module

public import Bertrand325.EisensteinIndependence
public import Bertrand325.ComparisonLocus
import Mathlib.Tactic

@[expose] public noncomputable section

open scoped UpperHalfPlane
open ModularForm EisensteinSeries
namespace Bertrand325

/-- The indexed Eisenstein triple at the same argument as the modular jet. -/
def eisensteinTriple (τ : ℍ) : Fin 3 → ℂ := ![E2 τ, E₄ τ, E₆ τ]

/-- Replacing all Eisenstein triples by their modular jets preserves the field
when each zeroth-order modular value is transcendental. The log coordinates
are shared, without assumptions about their ordering or choice. -/
theorem adjoin_log_jets_eq_eisenstein {ι κ : Type} (L : ι → ℂ) (τ : κ → ℍ)
    (ht : ∀ i, Transcendental ℚ (j (τ i))) :
    IntermediateField.adjoin ComplexAlgebraicNumbers
      (Set.range (Sum.elim L (fun im : κ × Fin 3 => modularJet (nome (τ im.1)) im.2))) =
    IntermediateField.adjoin ComplexAlgebraicNumbers
      (Set.range (Sum.elim L (fun im : κ × Fin 3 => eisensteinTriple (τ im.1) im.2))) := by
  let k := ComplexAlgebraicNumbers
  let x := Sum.elim L (fun im : κ × Fin 3 => modularJet (nome (τ im.1)) im.2)
  let y := Sum.elim L (fun im : κ × Fin 3 => eisensteinTriple (τ im.1) im.2)
  let X := IntermediateField.adjoin k (Set.range x)
  let Y := IntermediateField.adjoin k (Set.range y)
  change X = Y
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl i => exact IntermediateField.mem_adjoin_of_mem k ⟨Sum.inl i, rfl⟩
    | inr im =>
      obtain ⟨i, m⟩ := im
      have h (s : Fin 3) : eisensteinTriple (τ i) s ∈ Y.toSubfield :=
        IntermediateField.mem_adjoin_of_mem k ⟨Sum.inr (i, s), rfl⟩
      exact modular_jet_mem_of_eisenstein Y.toSubfield (τ i) (h 0) (h 1) (h 2) m
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl i => exact IntermediateField.mem_adjoin_of_mem k ⟨Sum.inl i, rfl⟩
    | inr im =>
      obtain ⟨i, m⟩ := im
      have h (s : Fin 3) : modularJet (nome (τ i)) s ∈ X.toSubfield :=
        IntermediateField.mem_adjoin_of_mem k ⟨Sum.inr (i, s), rfl⟩
      obtain ⟨h₂,h₄,h₆⟩ := eisenstein_mem_of_modular_jet X.toSubfield (τ i) (ht i) h
      change eisensteinTriple (τ i) m ∈ X.toSubfield
      fin_cases m
      · exact h₂
      · exact h₄
      · exact h₆

/-- The analytic-to-algebraic handoff: joint Eisenstein independence implies
joint modular-jet independence, without separately assuming Mahler–Manin. -/
theorem independent_log_jets_of_eisenstein {ι κ : Type} [Finite ι] [Finite κ]
    (L : ι → ℂ) (τ : κ → ℍ)
    (h : AlgebraicIndependent ComplexAlgebraicNumbers
      (Sum.elim L (fun im : κ × Fin 3 => eisensteinTriple (τ im.1) im.2))) :
    AlgebraicIndependent ComplexAlgebraicNumbers
      (Sum.elim L (fun im : κ × Fin 3 => modularJet (nome (τ im.1)) im.2)) := by
  have ht (i : κ) : Transcendental ℚ (j (τ i)) := by
    let f : Fin 2 → ι ⊕ (κ × Fin 3) := fun m => Sum.inr (i, m.succ)
    have hf : Function.Injective f := by
      intro a b hab
      exact Fin.succ_injective _ (congrArg Prod.snd (Sum.inr.inj hab))
    have he : Sum.elim L (fun im : κ × Fin 3 => eisensteinTriple (τ im.1) im.2) ∘ f =
        ![E₄ (τ i), E₆ (τ i)] := by
      funext m; fin_cases m <;> rfl
    exact transcendental_j_of_eisenstein_independent (τ i) (he ▸ h.comp f hf)
  rw [independent_iff_trdeg_adjoin_range, adjoin_log_jets_eq_eisenstein L τ ht]
  exact (independent_iff_trdeg_adjoin_range _).mp h

end Bertrand325
