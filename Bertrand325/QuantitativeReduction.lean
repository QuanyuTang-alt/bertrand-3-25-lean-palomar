module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

public section

namespace Bertrand325

/-- The standard diagonal step in the quantitative argument. If no positive
exponent gives a uniform lower bound, reindex counterexamples using `j+1`,
so that every scale exponent is positive. The sequence remains at complexity
at most `T j`; evaluation is nonzero but at most `exp(-(u j)^2)`.
This does not assert the gap property or construct an ultrapower. -/
theorem sequence_of_failed_exponential_bound {A : Type} (good : ℝ → A → Prop)
    (value : A → ℝ) (hpos : ∀ T p, 2 ≤ T → good T p → 0 < value p)
    (hfail : ¬ ∃ C : ℝ, 0 < C ∧ ∀ T p, 2 ≤ T → good T p →
      Real.exp (-T ^ C) < value p) :
    ∃ T u : ℕ → ℝ, ∃ P : ℕ → A, ∀ j,
      2 ≤ T j ∧ good (T j) (P j) ∧ u j = (T j) ^ (j+1) ∧
      0 < value (P j) ∧ value (P j) ≤ Real.exp (-(u j)^2) := by
  classical
  have H (j : ℕ) : ∃ T : ℝ, ∃ p : A, 2 ≤ T ∧ good T p ∧
      value p ≤ Real.exp (-(T ^ (2 * (j+1)))) := by
    let C : ℝ := ((2 * (j+1) : ℕ) : ℝ)
    have hj : ¬ ∀ T : ℝ, ∀ p : A, 2 ≤ T → good T p →
        Real.exp (-T ^ C) < value p := fun h => hfail ⟨C, by dsimp [C]; positivity, h⟩
    push Not at hj
    obtain ⟨T,p,hT,hp,hv⟩ := hj
    exact ⟨T,p,hT,hp,by simpa only [C, Real.rpow_natCast] using hv⟩
  choose T P hc using H
  refine ⟨T, (fun j => (T j)^(j+1)), P, ?_⟩
  intro j
  obtain ⟨hT,hg,hv⟩ := hc j
  refine ⟨hT,hg,rfl,hpos _ _ hT hg,?_⟩
  simpa only [← pow_mul, Nat.mul_comm 2 (j+1)] using hv

/-- At the diagonal scale, every fixed positive real power of the scale
ultimately dominates every fixed real power of the original complexity.
The claim holds on `atTop`, hence along any nonprincipal ultrafilter. -/
theorem diagonal_scale_complexity {T u : ℕ → ℝ} (hT : ∀ j, 2 ≤ T j)
    (hu : ∀ j, u j = T j ^ (j + 1)) {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    ∀ᶠ j in Filter.atTop, T j ^ d ≤ u j ^ ε := by
  obtain ⟨n, hn⟩ := exists_nat_ge (d / ε)
  filter_upwards [Filter.eventually_ge_atTop n] with j hj
  have hj' : (n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ j + 1 by omega)
  have hde : d ≤ ((j + 1 : ℕ) : ℝ) * ε :=
    (div_le_iff₀ hε).mp (hn.trans hj')
  rw [hu j, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hT j])]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [hT j]) hde

/-- The scales obtained in the quantitative contradiction diverge. -/
theorem diagonal_scale_tendsto {T u : ℕ → ℝ} (hT : ∀ j, 2 ≤ T j)
    (hu : ∀ j, u j = T j ^ (j + 1)) : Filter.Tendsto u Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_mono (f := fun j : ℕ => (2 : ℝ) ^ (j + 1))
  · intro j
    rw [hu]
    exact pow_le_pow_left₀ (by norm_num) (hT j) _
  · exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (Filter.tendsto_add_atTop_nat 1)

end Bertrand325
