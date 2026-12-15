module

public import Bertrand325.MainReduction
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open scoped UpperHalfPlane

namespace Bertrand325

/-- Bertrand's conjecture on the first two Euler derivatives of `J`,
as recorded in Waldschmidt's Conjecture 3.24. -/
def BertrandDerivatives : Prop :=
  ∀ {n : ℕ}, 2 ≤ n →
    ∀ (q : Fin n → ℂ), (∀ i, IsAlgebraicArgument (q i)) →
      ¬ AlgebraicIndependent ℚ (fun im : Fin n × Fin 3 => modularJet (q im.1) im.2) →
      ∃ i j, i ≠ j ∧ MultiplicativelyDependent (q i) (q j)

/-- Bertrand's classification of irreducible rational equations between two
modular values, as recorded in Waldschmidt's Conjecture 3.25. -/
def BertrandValues : Prop :=
  ∀ (q₁ q₂ : ℂ), IsAlgebraicArgument q₁ → IsAlgebraicArgument q₂ →
    ∀ P : QXY, Irreducible P → evalXY (J q₁) (J q₂) P = 0 →
      MultiplicativelyDependent q₁ q₂ ∧
        ∃ (s : ℕ) (_ : NeZero s) (c : ℚ), c ≠ 0 ∧
          P = Polynomial.C (Polynomial.C c) * cyclicModularPolynomial s

private theorem exists_basis_with_theta (S : Set ℂ) (hS : S.Finite)
    (hθ : theta ∈ S) :
    ∃ (r : ℕ) (L : Fin (r + 1) → ℂ), L 0 = theta ∧ LinearIndependent ℚ L ∧
      Submodule.span ℚ (Set.range L) = Submodule.span ℚ S := by
  classical
  have hind : LinearIndepOn ℚ id ({theta} : Set ℂ) :=
    (linearIndepOn_singleton_iff ℚ).mpr theta_ne_zero
  have hsub : ({theta} : Set ℂ) ⊆ S := Set.singleton_subset_iff.mpr hθ
  let T := hind.extend hsub
  letI : Fintype T := (hS.subset (hind.extend_subset hsub)).fintype
  let t : T := ⟨theta, hind.subset_extend hsub (Set.mem_singleton theta)⟩
  letI : Nonempty T := ⟨t⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := T)).ne'
  let e := Fintype.equivFinOfCardEq hr
  let f : Fin (r + 1) ≃ T := (Equiv.swap 0 (e t)).trans e.symm
  let L : Fin (r + 1) → ℂ := fun i => f i
  have hL₀ : L 0 = theta := by
    change ((e.symm (Equiv.swap 0 (e t) 0) : T) : ℂ) = theta
    rw [Equiv.swap_apply_left, Equiv.symm_apply_apply]
  have hL : LinearIndependent ℚ L :=
    (hind.linearIndepOn_extend hsub).linearIndependent_restrict.comp f f.injective
  have hT : Set.range L = T := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (f i).property
    · intro hx
      obtain ⟨i, hi⟩ := f.surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  refine ⟨r, L, hL₀, hL, ?_⟩
  rw [hT]
  exact hind.span_extend_eq_span hsub

/-- Choose a logarithmic basis containing the Tate period and apply the main
statement with the full index set, for pairwise independent arguments. -/
theorem jets_independent_of_pairwise (hmain : MainStatement) {n : ℕ}
    (hn : 0 < n) (q : Fin n → ℂ) (hq : ∀ i, IsAlgebraicArgument (q i))
    (hp : Pairwise (fun i j => ¬ MultiplicativelyDependent (q i) (q j))) :
    AlgebraicIndependent ℚ (fun im : Fin n × Fin 3 => modularJet (q im.1) im.2) := by
  classical
  let z (i : Fin n) := Complex.log (q i)
  have hz (i : Fin n) : Complex.exp (z i) = q i := Complex.exp_log (hq i).2.1
  let ell : Fin 0 → ℂ := Fin.elim0
  let S := logarithmGenerators z ell
  have hS : S.Finite := (Set.finite_range z |>.union (Set.finite_range ell)).insert theta
  obtain ⟨r, L, hθ, hL, hspan⟩ :=
    exists_basis_with_theta S hS (Set.mem_insert theta _)
  let I := (Finset.univ : Finset (Fin n))
  have hI : IsDependenceRepresentativeSet q I := by
    constructor
    · intro i
      refine ⟨⟨i, Finset.mem_univ i⟩, ?_⟩
      exact ⟨1, -1, Or.inl one_ne_zero, by simp [(hq i).2.1]⟩
    · intro i j h
      exact hp (fun h' => h (Subtype.ext h'))
  have h := (hmain hn q hq I hI z hz ell (fun a => a.elim0) L hθ hL hspan).1
  let f (im : Fin n × Fin 3) : Fin (r + 1) ⊕ (I × Fin 3) :=
    Sum.inr (⟨im.1, Finset.mem_univ im.1⟩, im.2)
  have hf : Function.Injective f := by
    intro a b he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inr.inj he)
    exact Prod.ext (congrArg Subtype.val h₁) h₂
  exact (h.comp f hf).restrictScalars (algebraMap ℚ ComplexAlgebraicNumbers).injective

private theorem evalXY_ne_zero_of_independent {x y : ℂ}
    (h : AlgebraicIndependent ℚ (fun i : Option Unit => i.elim y (fun _ => x)))
    {P : QXY} (hP : P ≠ 0) : evalXY x y P ≠ 0 := by
  let e : MvPolynomial (Option Unit) ℚ ≃ₐ[ℚ] QXY :=
    (MvPolynomial.optionEquivLeft ℚ Unit).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℚ Unit))
  let ex : Polynomial ℚ →ₐ[ℚ] ℂ := Polynomial.aeval x
  let ev : QXY →ₐ[ℚ] ℂ := Polynomial.eval₂AlgHom ex y (fun _ => Commute.all _ _)
  have hev : MvPolynomial.aeval (fun i : Option Unit => i.elim y (fun _ => x)) =
      ev.comp e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none =>
      simp [e, ev]
    | some i =>
      cases i
      simp [e, ev, ex, MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.aeval_X]
  intro h0
  apply hP
  have hh : MvPolynomial.aeval (fun i : Option Unit => i.elim y (fun _ => x)) (e.symm P) = 0 := by
    rw [hev, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
    simpa [ev, ex, evalXY] using h0
  simpa using congrArg e (h.eq_zero_of_aeval_eq_zero (e.symm P) hh)

private theorem transcendental_J_of_main (hmain : MainStatement) {q : ℂ}
    (hq : IsAlgebraicArgument q) : Transcendental ℚ (J q) := by
  have h := jets_independent_of_pairwise hmain (n := 1) (by decide) (fun _ => q)
    (fun _ => hq) (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
  exact h.transcendental ((0 : Fin 1), (0 : Fin 3))

/-- The two Bertrand conjectures follow from the precise main statement. -/
theorem bertrand_of_main (hmain : MainStatement) : BertrandDerivatives ∧ BertrandValues := by
  constructor
  · intro n hn q hq hdep
    by_contra! h
    exact hdep (jets_independent_of_pairwise hmain (lt_of_lt_of_le (by decide : 0 < 2) hn) q hq h)
  · intro q₁ q₂ hq₁ hq₂ P hP hroot
    have hd : MultiplicativelyDependent q₁ q₂ := by
      by_contra hn
      let q : Fin 2 → ℂ := ![q₁, q₂]
      have hq (i : Fin 2) : IsAlgebraicArgument (q i) := by
        fin_cases i
        · exact hq₁
        · exact hq₂
      have hp : Pairwise (fun i j => ¬ MultiplicativelyDependent (q i) (q j)) := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact hn
        · rintro ⟨a, b, hab, h⟩
          change q₂ ^ a * q₁ ^ b = 1 at h
          exact hn ⟨b, a, hab.symm, (mul_comm _ _).trans h⟩
        · exact False.elim (hij rfl)
      have hi := jets_independent_of_pairwise hmain (n := 2) (by decide) q hq hp
      let f (i : Option Unit) : Fin 2 × Fin 3 := (i.elim 1 (fun _ => 0), 0)
      have hf : Function.Injective f := by
        intro a b he
        cases a <;> cases b
        · rfl
        · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst he))
        · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst he))
        · exact congrArg some (Subsingleton.elim _ _)
      have hv : AlgebraicIndependent ℚ (fun i : Option Unit => i.elim (J q₂) (fun _ => J q₁)) := by
        convert hi.comp f hf using 1
        funext i
        cases i <;> rfl
      exact evalXY_ne_zero_of_independent hv hP.ne_zero hroot
    refine ⟨hd, ?_⟩
    obtain ⟨τ, hτ⟩ := exists_nome_lift hq₁.2.1 hq₁.2.2
    obtain ⟨σ, hσ⟩ := exists_nome_lift hq₂.2.1 hq₂.2.2
    have hJτ : j τ = J q₁ := (J_nome τ).symm.trans (congrArg J hτ)
    have hJσ : j σ = J q₂ := (J_nome σ).symm.trans (congrArg J hσ)
    have hdep : MultiplicativelyDependent (nome τ) (nome σ) := by
      simpa only [hτ, hσ] using hd
    have ht : Transcendental ℚ (j τ) := by
      rw [hJτ]
      exact transcendental_J_of_main hmain hq₁
    have hz : evalXY (j τ) (j σ) P = 0 := by
      simpa only [hJτ, hJσ] using hroot
    exact scalar_cyclic_of_dependent hdep ht hP hz

end Bertrand325
