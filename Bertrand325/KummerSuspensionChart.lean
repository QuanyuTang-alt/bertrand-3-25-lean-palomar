module

public import Bertrand325.KummerCovering
public import Bertrand325.KummerSuspension
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

/-- Complex points of the suspension on the open chart `x ≠ 0`. The fourth
coordinate is still present, so these are points of the given affine equations. -/
def KummerNonzeroChart (a : ℂ) := {v : Fin 4 → ℂ //
  v 0 ≠ 0 ∧ v 0 * v 1 = (v 2 - 1) * (v 2 - a) ∧ v 2 * v 3 = 1}

instance (a : ℂ) : TopologicalSpace (KummerNonzeroChart a) :=
  inferInstanceAs (TopologicalSpace {v : Fin 4 → ℂ //
    v 0 ≠ 0 ∧ v 0 * v 1 = (v 2 - 1) * (v 2 - a) ∧ v 2 * v 3 = 1})

/-- The chart obtained by deleting `x = 0` is the product of two punctured lines.
The coordinates of the inverse are `x`, `(z-1)(z-a)/x`, `z`, and `1/z`. -/
def kummerNonzeroChartHomeomorph (a : ℂ) :
    KummerNonzeroChart a ≃ₜ PuncturedComplex × PuncturedComplex := by
  change {v : Fin 4 → ℂ // v 0 ≠ 0 ∧ v 0 * v 1 = (v 2 - 1) * (v 2 - a) ∧
    v 2 * v 3 = 1} ≃ₜ _
  refine
    { toFun := fun v ↦ (⟨v.val 0, v.property.1⟩, ⟨v.val 2, ?_⟩)
      invFun := fun p ↦ ⟨![p.1.val, (p.2.val - 1) * (p.2.val - a) / p.1.val,
        p.2.val, p.2.val⁻¹], ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro h
    have hh := v.property.2.2
    rw [h, zero_mul] at hh
    exact zero_ne_one hh
  · change p.1.val ≠ 0 ∧ p.1.val * ((p.2.val - 1) * (p.2.val - a) / p.1.val) = _ ∧
      p.2.val * p.2.val⁻¹ = 1
    exact ⟨p.1.property, mul_div_cancel₀ _ p.1.property, mul_inv_cancel₀ p.2.property⟩
  · intro v
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · change (v.val 2 - 1) * (v.val 2 - a) / v.val 0 = v.val 1
      exact (div_eq_iff v.property.1).mpr (v.property.2.1.symm.trans (mul_comm _ _))
    · rfl
    · change (v.val 2)⁻¹ = v.val 3
      exact (eq_inv_of_mul_eq_one_right v.property.2.2).symm
  · intro p
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  · exact ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _ |>.prodMk
      (((continuous_apply 2).comp continuous_subtype_val).subtype_mk _)
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · change Continuous (fun p : PuncturedComplex × PuncturedComplex ↦
        (p.2.val - 1) * (p.2.val - a) / p.1.val)
      exact (((continuous_subtype_val.comp continuous_snd).sub continuous_const).mul
         ((continuous_subtype_val.comp continuous_snd).sub continuous_const)).div
         (continuous_subtype_val.comp continuous_fst) (fun p ↦ p.1.property)
    · exact continuous_subtype_val.comp continuous_snd
    · exact (continuous_subtype_val.comp continuous_snd).inv₀ (fun p ↦ p.2.property)

/-- Under the chart, the divisor `y=0` is precisely the product with
`{1,a}` in the second coordinate. This is the set-level compatibility needed
for the relative-cohomology step, not an excision or purity theorem. -/
theorem kummerNonzeroChart_divisor (a : ℂ) (v : KummerNonzeroChart a) :
    v.val 1 = 0 ↔ (kummerNonzeroChartHomeomorph a v).2.val = 1 ∨
      (kummerNonzeroChartHomeomorph a v).2.val = a := by
  have hv : v.val 0 * v.val 1 = (v.val 2 - 1) * (v.val 2 - a) := v.property.2.1
  unfold kummerNonzeroChartHomeomorph
  change v.val 1 = 0 ↔ v.val 2 = 1 ∨ v.val 2 = a
  rw [← sub_eq_zero (a := v.val 2) (b := 1), ← sub_eq_zero (a := v.val 2) (b := a),
    ← mul_eq_zero, ← hv, mul_eq_zero]
  exact ⟨Or.inr, fun h ↦ h.resolve_left v.property.1⟩

end Bertrand325
