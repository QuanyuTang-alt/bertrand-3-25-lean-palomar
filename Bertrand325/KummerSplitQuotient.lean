module

public import Bertrand325.EllipticKummerComparisonMHS
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Matrix OAI.NumberTheory.Transcendence.Groups

variable {ι R : Type} [Fintype ι] [CommRing R]

/-- The domain contains a Tate line and one two-dimensional Kummer block
for each logarithm. Identify the Tate lines and keep all endpoint coordinates. -/
def mergeKummerBlocks : (Option (ι × Bool) → R) →ₗ[R] (Option ι → R) where
  toFun v := Option.elim' (v none + ∑ i, v (some (i, false))) (fun i => v (some (i, true)))
  map_add' v w := by
    funext i
    cases i <;> simp [Finset.sum_add_distrib] <;> abel
  map_smul' c v := by
    funext i
    cases i <;> simp [smul_eq_mul, Finset.mul_sum, mul_add]

theorem mergeKummerBlocks_surjective : Function.Surjective (mergeKummerBlocks (ι := ι) (R := R)) := by
  intro v
  let w : Option (ι × Bool) → R :=
    Option.elim' (v none) (fun i => if i.2 then v (some i.1) else 0)
  refine ⟨w, ?_⟩
  funext i
  cases i <;> simp [mergeKummerBlocks, w]

/-- The diagonal action on the distinct Kummer extensions, including the
Tate character on the separate line. -/
def separateKummerAction (t : R) (L : ι → R) (v : Option (ι × Bool) → R) :
    Option (ι × Bool) → R :=
  Option.elim' (t * v none) fun i =>
    if i.2 then v (some i) else t * v (some i) + L i.1 * v (some (i.1, true))

/-- The same character and translations in the quotient coordinates. -/
def mergedKummerAction (t : R) (L : ι → R) (v : Option ι → R) : Option ι → R :=
  Option.elim' (t * v none + ∑ i, L i * v (some i)) (fun i => v (some i))

/-- The Tate-line quotient intertwines the same triangular formulas over
any coefficient ring, for the period matrix and for each Galois action. -/
theorem mergeKummerBlocks_action (t : R) (L : ι → R) (v : Option (ι × Bool) → R) :
    mergeKummerBlocks (separateKummerAction t L v) = mergedKummerAction t L (mergeKummerBlocks v) := by
  funext i
  cases i <;> simp [mergeKummerBlocks, separateKummerAction, mergedKummerAction,
    Finset.sum_add_distrib, Finset.mul_sum, mul_add] <;> abel

/-- With the actual logarithms and Tate period, the quotient is the previously
computed merged comparison, entry for entry. -/
theorem mergeKummerBlocks_comparison [DecidableEq ι] (L : ι → ℂ)
    (v : Option (ι × Bool) → ℂ) :
    mergeKummerBlocks (separateKummerAction theta L v) =
      (kummerComputedComparison L).val *ᵥ (mergeKummerBlocks v) := by
  rw [mergeKummerBlocks_action, kummerComputedComparison, kummerAffine_mulVec]
  rfl

end Bertrand325
