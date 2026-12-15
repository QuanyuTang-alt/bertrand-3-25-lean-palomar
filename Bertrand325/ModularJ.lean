module

public import Bertrand325.Nomes
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public noncomputable section

open scoped UpperHalfPlane

namespace Bertrand325

/-- The normalized classical modular invariant on the upper half-plane. -/
def j (τ : ℍ) : ℂ := ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ

/-- The nome version of the modular invariant. Its mathematical domain is
`0 < ‖q‖ < 1`; no claim is made about the extension outside that domain. -/
def J (q : ℂ) : ℂ :=
  UpperHalfPlane.cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ) q ^ 3 /
    UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : ℍ → ℂ) q

/-- On every lift, the nome definition agrees with the classical modular invariant. -/
theorem J_nome (τ : ℍ) : J (nome τ) = j τ := by
  have hnome : nome τ = Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [nome, theta, Function.Periodic.qParam]
  rw [J, hnome, SlashInvariantFormClass.eq_cuspFunction _ τ one_mem_strictPeriods_SL one_ne_zero,
    SlashInvariantFormClass.eq_cuspFunction _ τ one_mem_strictPeriods_SL one_ne_zero]
  rfl

/-- The formula in terms of the two normalized Eisenstein series. -/
theorem j_eq_eisenstein (τ : ℍ) :
    j τ = 1728 * ModularForm.E₄ τ ^ 3 / (ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2) := by
  have h : ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 ≠ 0 := by
    intro h0
    apply ModularForm.discriminant_ne_zero τ
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, h0, zero_div]
  rw [j, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  field_simp

/-- The normalized value is independent of the choice of lift. -/
theorem j_eq_of_nome_eq {τ σ : ℍ} (h : nome τ = nome σ) : j τ = j σ := by
  rw [← J_nome τ, ← J_nome σ, h]

end Bertrand325
