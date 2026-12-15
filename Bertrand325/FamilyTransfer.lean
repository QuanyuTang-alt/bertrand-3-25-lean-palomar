module

public import Bertrand325.ModularTransfer
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open scoped UpperHalfPlane IntermediateField

/-- Assemble the affine modular transfers for a finite family. Over a field
containing the representative jets, adjoining all jets amounts to adjoining
just the zeroth-order values, and the latter extension is finite. The required
analytic identities are supplied individually; this lemma does not assert
that they exist for every multiplicative class. -/
theorem finite_family_transfer {ι : Type} [Finite ι]
    (τ : ι → ℍ) (rep : ι → ι) (K : Subfield ℂ)
    (hrep : ∀ i m, modularJet (nome (τ (rep i))) m ∈ K)
    (ht : ∀ i, Transcendental ℚ (j (τ (rep i))))
    (heq : ∀ i, ∃ r s : ℚ, ∃ hp : 0 < r, ∃ P : QXY,
      τ i = affineUpper r s hp (τ (rep i)) ∧ Irreducible P ∧
      ∀ w : ℍ, evalXY (j w) (j (affineUpper r s hp w)) P = 0) :
    IntermediateField.adjoin K (Set.range fun im : ι × Fin 3 => modularJet (nome (τ im.1)) im.2) =
      IntermediateField.adjoin K (Set.range fun i => j (τ i)) ∧
    FiniteDimensional K (IntermediateField.adjoin K (Set.range fun i => j (τ i))) := by
  let S : Set ℂ := Set.range fun i => j (τ i)
  let T : Set ℂ := Set.range fun im : ι × Fin 3 => modularJet (nome (τ im.1)) im.2
  change IntermediateField.adjoin K T = IntermediateField.adjoin K S ∧
    FiniteDimensional K (IntermediateField.adjoin K S)
  have hz (i : ι) : (∀ m, modularJet (nome (τ i)) m ∈ K⟮j (τ i)⟯) ∧ IsIntegral K (j (τ i)) := by
    obtain ⟨r, s, hp, P, hi, hirr, hP⟩ := heq i
    obtain ⟨h1, h2, _⟩ := modular_transfer_of_affine_identity hp (τ (rep i)) hirr
      (ht i) hP K (hrep i)
    rw [hi]
    exact ⟨h1, h2⟩
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i, m⟩, rfl⟩
    have hs : {j (τ i)} ⊆ S := Set.singleton_subset_iff.mpr (Set.mem_range_self i)
    exact IntermediateField.adjoin.mono K _ _ hs ((hz i).1 m)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.mem_adjoin_of_mem K ⟨(i, 0), J_nome (τ i)⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun _ ⟨i, hi⟩ => hi ▸ (hz i).2)

end Bertrand325
