module

public import Bertrand325.KummerFiltration
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public noncomputable section

namespace Bertrand325

/-- A single number field contains the Kummer endpoints and the square
root of minus one. The endpoints are units different from one. -/
theorem exists_kummerCoefficientField {r : ℕ} (L : Fin r → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L))
    (halg : ∀ i, IsAlgebraic ℚ (Complex.exp (L i))) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
      ∃ (ι : E) (α : Fin r → Eˣ), (ι : ℂ) = Complex.I ∧
        (∀ i, ((α i : E) : ℂ) = Complex.exp (L i)) ∧
        ∀ i, IsUnit ((α i : E) - 1) := by
  let T := insert Complex.I (Set.range fun i => Complex.exp (L i))
  let E := IntermediateField.adjoin ℚ T
  have hT : T.Finite := (Set.finite_range _).insert _
  letI : Finite T := hT
  have hE : FiniteDimensional ℚ E := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro z (rfl | ⟨i, rfl⟩)
    · exact Complex.isIntegral_I ℚ
    · exact (halg i).isIntegral
  let j : E := ⟨Complex.I, IntermediateField.mem_adjoin_of_mem _ (Or.inl rfl)⟩
  let a (i : Fin r) : E :=
    ⟨Complex.exp (L i), IntermediateField.mem_adjoin_of_mem _ (Or.inr ⟨i, rfl⟩)⟩
  have hne (i : Fin r) : a i ≠ 0 := fun hz => Complex.exp_ne_zero (L i)
    (congrArg Subtype.val hz)
  let α (i : Fin r) := Units.mk0 (a i) (hne i)
  refine ⟨E, hE, j, α, rfl, fun _ => rfl, fun i => ?_⟩
  apply isUnit_iff_ne_zero.mpr
  intro he
  have hy : a i = 1 := sub_eq_zero.mp he
  exact kummer_endpoint_ne_one L hL i (congrArg Subtype.val hy)

end Bertrand325
