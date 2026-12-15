module

public import Bertrand325.ComparisonPrecision
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public noncomputable section

namespace Bertrand325

open Filter

/-- A nonprincipal scale filter for setting U at the positive infinite
scale represented by the natural numbers. -/
def comparisonScale : Ultrafilter ℕ := Ultrafilter.of atTop

theorem comparisonScale_le_atTop : (comparisonScale : Filter ℕ) ≤ atTop :=
  Ultrafilter.of_le atTop

theorem comparisonScale_infinite :
    Tendsto (fun n : ℕ => (n : ℝ)) (comparisonScale : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.mono_left comparisonScale_le_atTop

/-- Countable saturation for internal sets in the sequence presentation.
Eventually realizable finite initial segments give a single germ realizing
all the conditions. The index of the initial segment can grow along the scale. -/
theorem comparisonScale_countableSaturation {X : Type*} [Nonempty X]
    (A : ℕ → ℕ → Set X)
    (hA : ∀ k, ∀ᶠ j in (comparisonScale : Filter ℕ), ∃ x, ∀ i < k, x ∈ A i j) :
    ∃ q : ℕ → X, ∀ i, ∀ᶠ j in (comparisonScale : Filter ℕ), q j ∈ A i j := by
  classical
  let good (j k : ℕ) := ∃ x, ∀ i < k, x ∈ A i j
  let count (j : ℕ) := Nat.findGreatest (good j) j
  have hgood (j : ℕ) : good j (count j) :=
    Nat.findGreatest_spec (Nat.zero_le j) ⟨Classical.choice ‹Nonempty X›,
      fun i hi => (Nat.not_lt_zero i hi).elim⟩
  choose q hq using hgood
  refine ⟨q, fun i => ?_⟩
  filter_upwards [hA (i + 1), comparisonScale_le_atTop (eventually_ge_atTop (i + 1))] with j hj hji
  have hbound : i + 1 ≤ count j := Nat.le_findGreatest hji hj
  exact hq j i (Nat.lt_of_succ_le hbound)

end Bertrand325
