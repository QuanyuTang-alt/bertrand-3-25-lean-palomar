module

public import Bertrand325.PeriodDimensionApplication
public import Bertrand325.BertrandCorollary
import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public noncomputable section

namespace Bertrand325

open Matrix OAI.NumberTheory.Transcendence.Groups
open scoped UpperHalfPlane

private def jointBasisEquiv {J : Type} (r : ℕ) :
    (Fin (r + 1) ⊕ J) ≃ Option (Fin r ⊕ J) where
  toFun
    | .inl i => ((finSuccEquiv r) i).map Sum.inl
    | .inr j => some (.inr j)
  invFun
    | none => .inl 0
    | some (.inl i) => .inl i.succ
    | some (.inr j) => .inr j
  left_inv := by
    rintro (i | j)
    · cases h : finSuccEquiv r i with
      | none => simp only [finSuccEquiv_eq_none] at h; subst i; simp
      | some j => simp only [finSuccEquiv_eq_some] at h; subst i; simp
    · rfl
  right_inv := by
    rintro (_ | (i | j)) <;> simp

/-- The ordinary graph bound for the normalized representatives suffices for
the manuscript's statement with an arbitrary indexed rational log basis. -/
theorem representative_jet_independence_of_periodGroup_bound
    (hS : LogarithmicIndependence)
    (hbound : ∀ {n r : ℕ} (τ : Fin (n + 1) → ℍ) (L : Fin r → ℂ),
      (∀ i, IsAlgebraic ℚ (nome (τ i))) →
      Pairwise (fun i j => ¬ MultiplicativelyDependent (nome (τ i)) (nome (τ j))) →
      LinearIndependent ℚ (Option.elim' theta L) →
      (∀ a, IsAlgebraic ℚ (Complex.exp (L a))) →
      (∀ i, theta * (τ i : ℂ) ∈ Submodule.span ℚ (Set.range (Option.elim' theta L))) →
      zdim ((ellipticKummerTateComputedSys τ L).mt id :
          Set (GL (ellipticKummerSumIndex (Fin r) (n + 1) ⊕ Option Empty) ℂ)) ≤
        (Algebra.trdeg ComplexAlgebraicNumbers
          (IntermediateField.adjoin ComplexAlgebraicNumbers
            (Set.range (ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i)))))).toNat) :
    RepresentativeJetIndependence := by
  intro κ _ _ r τ L ht hdiff hθ hL hLalg hspan
  let n := Fintype.card κ - 1
  have hn : Fintype.card κ = n + 1 := by
    dsimp only [n]
    have := Fintype.card_pos (α := κ)
    omega
  let e := Fintype.equivFinOfCardEq hn
  let t : Fin (n + 1) → ℍ := τ ∘ e.symm
  let L' : Fin r → ℂ := L ∘ Fin.succ
  have hL' : Option.elim' theta L' = L ∘ (finSuccEquiv r).symm := by
    funext i
    cases i <;> simp [hθ, L']
  have hspan' (i : Fin (n + 1)) :
      theta * (t i : ℂ) ∈ Submodule.span ℚ (Set.range (Option.elim' theta L')) := by
    rw [hL', (finSuccEquiv r).symm.surjective.range_comp]
    exact hspan (e.symm i)
  have hind : Pairwise (fun i j => ¬ MultiplicativelyDependent (nome (t i)) (nome (t j))) :=
    fun i j hij => hdiff (e.symm.injective.ne hij)
  have hLind : LinearIndependent ℚ (Option.elim' theta L') := by
    rw [hL']
    exact hL.comp _ (finSuccEquiv r).symm.injective
  have h := joint_independence_of_periodGroup_bound t L' hS
    (fun i => ht (e.symm i)) hind hLind hspan'
    (hbound t L' (fun i => ht (e.symm i)) hind hLind (fun a => hLalg a.succ) hspan')
  let f := (Equiv.sumCongr (Equiv.refl (Fin (r + 1)))
    (Equiv.prodCongr e (Equiv.refl (Fin 3)))).trans (jointBasisEquiv r)
  convert h.comp f f.injective using 1
  funext i
  rcases i with i | ⟨j, k⟩
  · rcases h : finSuccEquiv r i with _ | a
    · have hi := finSuccEquiv_eq_none.mp h
      subst i
      simp [f, jointBasisEquiv, hθ]
    · have hi := finSuccEquiv_eq_some.mp h
      subst i
      simp [f, jointBasisEquiv, L']
  · simp [f, jointBasisEquiv, t]

end Bertrand325
