module

public import Bertrand325.KummerMTDimension
public import Bertrand325.KummerMHS
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Shape
import Mathlib.Tactic.Ring

public noncomputable section

namespace Bertrand325

open Matrix OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem kummerNativeSystem_P (L : ι → ℂ) :
    (Example.system L).P = kummerAffine (Units.mk0 theta theta_ne_zero) L := by
  apply Units.ext
  rw [Example.system_P, Example.element_val, kummerAffine_matrix]
  ext (i | i) (j | j) <;> simp [theta, tatePeriod]

theorem kummerNativeSystem_T (L : ι → ℂ) (t : HT) :
    (Example.system L).T t = (kummerComputedMHS L).action t := by
  apply Units.ext
  have ht : ((t.1 : ℂ) * (t.2 : ℂ))⁻¹ = hodgeChar (-1, -1) t := by
    calc
      _ = (((t.1 * t.2)⁻¹ : ℂˣ) : ℂ) := by simp [Units.val_inv_eq_inv_val]
      _ = (((t.1⁻¹ * t.2⁻¹) : ℂˣ) : ℂ) := by rw [_root_.mul_inv_rev, mul_comm]
      _ = _ := by simp [hodgeChar_apply, Units.val_inv_eq_inv_val]
  have ht' : (t.2 : ℂ)⁻¹ * (t.1 : ℂ)⁻¹ = hodgeChar (-1, -1) t := by
    simp [hodgeChar_apply, mul_comm]
  rw [Example.system_T, Example.element_val, kummerComputedMHS_action_matrix]
  ext (i | i) (j | j) <;>
    simp [ht, ht', Units.val_inv_eq_inv_val, theta, tatePeriod, div_eq_mul_inv, smul_eq_mul] <;> ring

end Bertrand325

#print axioms Bertrand325.kummerNativeSystem_P
#print axioms Bertrand325.kummerNativeSystem_T
