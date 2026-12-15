module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic

public section

namespace Bertrand325

open Cardinal

/-- The last dimension-counting step of the period argument: an algebraic
spanning family with at most as many entries as the transcendence degree is
independent, and the lower bound is an equality. -/
theorem independent_of_trdeg_lower_bound {R A : Type} [Field R] [Field A]
    [Algebra R A] {n : ℕ} (v : Fin n → A)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin R (Set.range v)) A)
    (hlower : (n : Cardinal) ≤ Algebra.trdeg R A) :
    AlgebraicIndependent R v ∧ Algebra.trdeg R A = n := by
  let := halg
  have hb : IsTranscendenceBasis R v :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite R v (by simpa using hlower)
  exact ⟨hb.1, by simpa using hb.cardinalMk_eq_trdeg.symm⟩

/-- Once the logarithms and the representative triples are proved to give the
indicated bases, the relative degree follows by the tower formula. Separate
this numerical step from the geometric independence and transfer arguments. -/
theorem relative_trdeg_of_joint {R F E : Type} [Field R] [Field F] [Field E]
    [Algebra R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E] {r k : ℕ}
    (hF : Algebra.trdeg R F = ((r+1 : ℕ) : Cardinal))
    (hE : Algebra.trdeg R E = ((r+1+3*k : ℕ) : Cardinal)) :
    Algebra.trdeg F E = ((3*k : ℕ) : Cardinal) := by
  have ht := trdeg_add_eq R F (A := E)
  rw [hF, hE] at ht
  have hfin : Algebra.trdeg F E < Cardinal.aleph0 := by
    have hle : Algebra.trdeg F E ≤ (↑(r+1) : Cardinal) + Algebra.trdeg F E := le_add_self
    rw [ht] at hle
    exact hle.trans_lt Cardinal.natCast_lt_aleph0
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
  have heq : (m : Cardinal) = Algebra.trdeg F E := hm.symm
  rw [← heq, ← Nat.cast_add] at ht
  have hnat : r + 1 + m = r + 1 + 3*k := by exact_mod_cast ht
  rw [← heq, show m = 3*k by omega]

end Bertrand325
