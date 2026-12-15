module
public import Bertrand325.FiniteRelationBlocks
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public noncomputable section
open MvPolynomial Filter
open scoped IntermediateField.algebraAdjoinAdjoin

namespace Bertrand325

/-- The coordinate algebra of an ordinary point is the quotient by its actual
ideal of relations, not an arbitrarily chosen locus. -/
theorem trdeg_ordinary_locus {k K ι : Type} [Field k] [Field K] [Algebra k K]
    (v : ι → K) :
    Algebra.trdeg k (MvPolynomial ι k ⧸ relationIdeal (R := k) v) =
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range v)) := by
  let ev := aeval (R := k) v
  have hker : RingHom.ker ev.rangeRestrict.toRingHom = relationIdeal (R := k) v := by
    ext p
    change ev.rangeRestrict p = 0 ↔ ev p = 0
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have h := (Ideal.quotientKerAlgEquivOfSurjective ev.rangeRestrict_surjective).trdeg_eq
  change Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker ev.rangeRestrict.toRingHom) =
    Algebra.trdeg k (aeval (R := k) v).range at h
  rw [hker, aeval_range] at h
  have ht := trdeg_add_eq k (Algebra.adjoin k (Set.range v))
    (A := IntermediateField.adjoin k (Set.range v))
  have hz : Algebra.trdeg (Algebra.adjoin k (Set.range v))
      (IntermediateField.adjoin k (Set.range v)) = 0 := trdeg_eq_zero
  rw [hz, add_zero] at ht
  exact h.trans ht

/-- A single finite list of equations for the ordinary locus works in every
field extension of the coefficient field. -/
theorem exists_equations_ordinary_locus {k K ι : Type} [Field k] [Field K] [Algebra k K]
    [Finite ι] (v : ι → K) : ∃ S : Finset (MvPolynomial ι k),
    (∀ p ∈ S, aeval v p = 0) ∧
    ∀ (E : Type) [Field E] [Algebra k E],
      zeroLocus E (relationIdeal (R := k) v) = {w | ∀ p ∈ S, aeval w p = 0} := by
  classical
  have h : (relationIdeal (R := k) v).FG := Ideal.fg_of_isNoetherianRing _
  obtain ⟨S, hS⟩ := h
  have hs : Ideal.span (↑S : Set (MvPolynomial ι k)) = relationIdeal (R := k) v := hS
  refine ⟨S, fun p hp => ?_, ?_⟩
  · change p ∈ relationIdeal (R := k) v
    rw [← hs]
    exact Ideal.subset_span hp
  · intro E _ _
    rw [← hs, zeroLocus_span]
    rfl

/-- At a fixed ordinary point, the very same finite list generates every
polynomial relation that holds eventually in an algebraic polynomial sequence.
This is the ideal-generation step for the constant point in the germ model. -/
theorem eventually_generates_relations_at_fixed_point {k K ι J : Type}
    [Field k] [Field K] [Algebra k K] [Finite ι]
    (v : ι → K) (l : Filter J) :
    ∃ S : Finset (MvPolynomial ι k),
      (∀ f ∈ S, aeval v f = 0) ∧
      ∀ P : J → MvPolynomial ι k,
        (∀ᶠ j in l, aeval v (P j) = 0) ↔
          ∃ c : J → S → MvPolynomial ι k,
            ∀ᶠ j in l, ∑ f : S, c j f * f.1 = P j := by
  classical
  have hfg : (relationIdeal (R := k) v).FG := Ideal.fg_of_isNoetherianRing _
  obtain ⟨S, hS⟩ := hfg
  have hS' : Ideal.span (↑S : Set (MvPolynomial ι k)) = relationIdeal (R := k) v := hS
  have hz (f : MvPolynomial ι k) (hf : f ∈ S) : aeval v f = 0 := by
    change f ∈ relationIdeal (R := k) v
    rw [← hS']
    exact Ideal.subset_span hf
  refine ⟨S, hz, fun P => ⟨?_, ?_⟩⟩
  · intro hP
    have h (j : J) : ∃ c : S → MvPolynomial ι k,
        aeval v (P j) = 0 → ∑ f : S, c f * f.1 = P j := by
      by_cases hzero : aeval v (P j) = 0
      · have hmem : P j ∈ Ideal.span (↑S : Set (MvPolynomial ι k)) := by
          rw [hS']
          exact hzero
        change P j ∈ Submodule.span (MvPolynomial ι k) (↑S : Set (MvPolynomial ι k)) at hmem
        obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.mp hmem
        exact ⟨c, fun _ => by simpa only [smul_eq_mul] using hc⟩
      · exact ⟨0, fun hf => (hzero hf).elim⟩
    choose c hc using h
    exact ⟨c, hP.mono fun j hj => hc j hj⟩
  · rintro ⟨c, hc⟩
    apply hc.mono
    intro j hj
    rw [← hj, map_sum]
    apply Finset.sum_eq_zero
    intro f _
    rw [map_mul, hz f.1 f.2, mul_zero]

/-- A finite indexed tuple is independent exactly when the field it generates
has transcendence degree equal to the number of its indices. -/
theorem independent_iff_trdeg_adjoin_range {k K ι : Type} [Field k] [Field K]
    [Algebra k K] [Finite ι] (v : ι → K) :
    AlgebraicIndependent k v ↔
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range v)) = Cardinal.mk ι := by
  let e := (aeval (R := k) v).rangeRestrict
  have he := (aeval (R := k) v).rangeRestrict_surjective
  have ht := trdeg_add_eq k (Algebra.adjoin k (Set.range v))
    (A := IntermediateField.adjoin k (Set.range v))
  have hz : Algebra.trdeg (Algebra.adjoin k (Set.range v))
      (IntermediateField.adjoin k (Set.range v)) = 0 := trdeg_eq_zero
  rw [hz, add_zero] at ht
  have hd : Algebra.trdeg k (IntermediateField.adjoin k (Set.range v)) =
      Algebra.trdeg k (aeval (R := k) v).range := by
    rw [aeval_range]
    exact ht.symm
  have hpoly : Algebra.trdeg k (MvPolynomial ι k) = Cardinal.mk ι := by simp
  constructor
  · intro hi
    have hinj : Function.Injective e := fun _ _ h => hi (congrArg Subtype.val h)
    exact hd.trans ((AlgEquiv.ofBijective e ⟨hinj, he⟩).trdeg_eq.symm.trans hpoly)
  · intro hi
    have hinj := injective_of_surjective_of_trdeg_eq e he (hpoly.trans (hi.symm.trans hd))
    intro p q hpq
    exact hinj (Subtype.ext hpq)

end Bertrand325
