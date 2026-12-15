module

public import Bertrand325.Logarithms
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Logic.Equiv.Option

@[expose] public noncomputable section

namespace Bertrand325

open Module Set

/-- The logarithm statement with a distinguished positive Tate period. -/
def TateLogIndependence : Prop :=
  ∀ (r : ℕ) (L : Fin r → ℂ), LinearIndependent ℚ (Option.elim' theta L) →
    (∀ j, IsAlgebraic ℚ (Complex.exp (L j))) →
    AlgebraicIndependent ℚ (Option.elim' theta L)

/-- Every rationally independent family of algebraic logarithms lies in the
span of such a family beginning with the positive Tate period. -/
theorem logarithmicIndependence_of_tate_log (hT : TateLogIndependence) :
    LogarithmicIndependence := by
  classical
  intro n z hz hza
  let S := insert theta (Set.range z)
  let V := Submodule.span ℚ S
  let z₀ : V := ⟨theta, Submodule.subset_span (Set.mem_insert _ _)⟩
  have h0 : z₀ ≠ 0 := fun h => theta_ne_zero (congrArg Subtype.val h)
  have hs : LinearIndepOn ℚ id {z₀} := (linearIndepOn_singleton_iff ℚ).mpr h0
  let B := Basis.extend hs
  let i₀ : hs.extend (Set.subset_univ {z₀}) :=
    ⟨z₀, hs.subset_extend _ (Set.mem_singleton z₀)⟩
  let b : (hs.extend (Set.subset_univ {z₀})) → ℂ := V.subtype ∘ B
  have hb : LinearIndependent ℚ b := B.linearIndependent.map' V.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  haveI : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ ((Set.finite_range z).insert theta)
  haveI : Finite (hs.extend (Set.subset_univ {z₀})) := B.linearIndependent.finite
  let ι := {i : hs.extend (Set.subset_univ {z₀}) // i ≠ i₀}
  letI := Fintype.ofFinite ι
  let r := Fintype.card ι
  let e : Option (Fin r) ≃ hs.extend (Set.subset_univ {z₀}) :=
    (Equiv.optionCongr (Fintype.equivFin ι).symm).trans (Equiv.optionSubtypeNe i₀)
  let L : Fin r → ℂ := fun j => b (e (some j))
  have he : b ∘ e = Option.elim' theta L := by
    funext j
    cases j with
    | none =>
      change (B i₀ : ℂ) = theta
      rw [Basis.extend_apply_self]
    | some j => rfl
  have hbspan : Submodule.span ℚ (Set.range b) = V := by
    change Submodule.span ℚ (Set.range (V.subtype ∘ B)) = V
    rw [Set.range_comp, ← Submodule.map_span, B.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have heSpan : Submodule.span ℚ (Set.range (Option.elim' theta L)) = V := by
    rw [← he, e.surjective.range_comp, hbspan]
  have halg : ∀ j, IsAlgebraic ℚ (Complex.exp (L j)) := by
    intro j
    apply algebraic_exp_of_mem_span (S := S) ?_ (B (e (some j))).property
    intro t ht
    rcases ht with rfl | ⟨i, rfl⟩
    · rw [theta, Complex.exp_two_pi_mul_I]
      exact isAlgebraic_one
    · exact hza i
  have hind := hT r L (he ▸ hb.comp e e.injective) halg
  apply algebraicIndependent_of_linearIndependent_mem_span _ hind _ hz
  intro j
  rw [heSpan]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self _))

end Bertrand325
