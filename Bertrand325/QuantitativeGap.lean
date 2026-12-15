module
public import Bertrand325.QuantitativeReduction
public import Bertrand325.ResidueIsolation
public import Mathlib.Order.Filter.Ultrafilter.Defs

public section
namespace Bertrand325
open Filter

/-- The sequence gap at every diverging scale yields a uniform exponential
bound for nonzero evaluations. The gap itself must come from comparison. -/
theorem exponential_bound_of_sequence_gap {A : Type} (good : ℝ → A → Prop)
    (value : A → ℝ) (hpos : ∀ T p, 2 ≤ T → good T p → 0 < value p)
    (hgap : ∀ (T u : ℕ → ℝ) (P : ℕ → A),
      (∀ j, 2 ≤ T j ∧ good (T j) (P j)) →
      Tendsto u atTop atTop →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, T j ≤ u j ^ ε) →
      negligibleAtOne atTop u (fun j => value (P j)) →
      ∀ᶠ j in atTop, value (P j) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ T p, 2 ≤ T → good T p →
      Real.exp (-T ^ C) < value p := by
  by_contra hfail
  obtain ⟨T, u, P, h⟩ := sequence_of_failed_exponential_bound good value hpos hfail
  have hT (j : ℕ) : 2 ≤ T j := (h j).1
  have hu (j : ℕ) : u j = T j ^ (j + 1) := (h j).2.2.1
  have hnegl : negligibleAtOne atTop u (fun j => value (P j)) := by
    refine ⟨2, by norm_num, Eventually.of_forall ?_⟩
    intro j
    rw [abs_of_pos (h j).2.2.2.1, show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast]
    exact (h j).2.2.2.2
  have hz := hgap T u P (fun j => ⟨hT j, (h j).2.1⟩)
    (diagonal_scale_tendsto hT hu)
    (fun ε hε => by simpa using diagonal_scale_complexity hT hu hε 1) hnegl
  obtain ⟨j, hj⟩ := hz.exists
  exact (h j).2.2.2.1.ne' hj
/-- The diagonal argument only needs gap along one nonprincipal ultrafilter;
all the counterexample bounds hold eventually already in the cofinite filter. -/
theorem exponential_bound_of_ultrafilter_gap {A : Type} (good : ℝ → A → Prop)
    (value : A → ℝ) (hpos : ∀ T p, 2 ≤ T → good T p → 0 < value p)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hgap : ∀ (T u : ℕ → ℝ) (P : ℕ → A),
      (∀ᶠ j in (U : Filter ℕ), 2 ≤ T j ∧ good (T j) (P j)) →
      Tendsto u (U : Filter ℕ) atTop →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in (U : Filter ℕ), T j ≤ u j ^ ε) →
      negligibleAtOne (U : Filter ℕ) u (fun j => value (P j)) →
      ∀ᶠ j in (U : Filter ℕ), value (P j) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ T p, 2 ≤ T → good T p →
      Real.exp (-T ^ C) < value p := by
  by_contra hfail
  obtain ⟨T, u, P, h⟩ := sequence_of_failed_exponential_bound good value hpos hfail
  have hT (j : ℕ) : 2 ≤ T j := (h j).1
  have hu (j : ℕ) : u j = T j ^ (j + 1) := (h j).2.2.1
  have hn : negligibleAtOne (U : Filter ℕ) u (fun j => value (P j)) := by
    refine ⟨2, by norm_num, Eventually.of_forall ?_⟩
    intro j
    rw [abs_of_pos (h j).2.2.2.1, show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast]
    exact (h j).2.2.2.2
  have hz := hgap T u P (Eventually.of_forall fun j => ⟨hT j, (h j).2.1⟩)
    ((diagonal_scale_tendsto hT hu).mono_left hU)
    (fun ε hε => hU (by simpa using diagonal_scale_complexity hT hu hε 1)) hn
  obtain ⟨j, hj⟩ := hz.exists
  exact (h j).2.2.2.1.ne' hj

end Bertrand325
