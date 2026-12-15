module

public import Bertrand325.KummerTranslationKernel
public import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open Matrix OAI.NumberTheory.Transcendence.Groups
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The full affine parameterization's actual matrix coordinates. -/
theorem kummerAffine_matrix (t : ℂˣ) (u : ι → ℂ) :
    (kummerAffine t u).val = fun i j : Option ι ↦
      match i,j with
      | none,none => (t:ℂ)
      | none,some a => u a
      | some a,none => 0
      | some a,some b => if a=b then 1 else 0 := by
  apply Matrix.ext
  intro i j
  have hcol : ((kummerAffine t u).val *ᵥ Pi.single j 1) i = (kummerAffine t u).val i j := by
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [← hcol,kummerAffine_mulVec]
  cases i <;> cases j <;> simp [Pi.single_apply,eq_comm]

/-- The true inverse of the full affine parameterization. -/
theorem kummerAffine_inv (t : ℂˣ) (u : ι → ℂ) :
    (kummerAffine t u)⁻¹=kummerAffine t⁻¹ (fun i ↦ -(t:ℂ)⁻¹*u i) := by
  apply Units.ext
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have he : glLinear ((kummerAffine t u)⁻¹)=(kummerAffineEquiv t u).symm := by
    rw [map_inv,kummerAffine,glLinear.apply_symm_apply]
    rfl
  rw [← glLinear_apply,he,kummerAffine_mulVec]
  funext j
  cases j with
  | some i => rfl
  | none =>
    change (v none-∑ i, u i*v (some i))/(t:ℂ)=
      ((t⁻¹:ℂˣ):ℂ)*v none+∑ i, (-(t:ℂ)⁻¹*u i)*v (some i)
    rw [Units.val_inv_eq_inv_val,div_eq_mul_inv,sub_mul,Finset.sum_mul]
    have hn : (∑ i, (-(t:ℂ)⁻¹*u i)*v (some i)) = -(∑ i, u i*v (some i)*(t:ℂ)⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hn]
    ring

/-- Regularity includes inverse coordinates; this is an actual map into GL. -/
theorem kummerAffine_regular :
    Regular (fun tu : ℂˣ × (ι → ℂ) ↦ kummerAffine tu.1 tu.2) := by
  apply regular_units_iff.mpr
  constructor
  · apply regular_matrix
    intro i j
    rw [show (fun tu : ℂˣ × (ι → ℂ) ↦ (kummerAffine tu.1 tu.2).val i j) =
      (fun tu ↦ match i,j with
        | none,none => (tu.1:ℂ)
        | none,some a => tu.2 a
        | some a,none => 0
        | some a,some b => if a=b then 1 else 0) from funext fun tu ↦ congrFun (congrFun (kummerAffine_matrix tu.1 tu.2) i) j]
    cases i <;> cases j <;> fun_prop
  · apply regular_matrix
    intro i j
    simp only [kummerAffine_inv]
    rw [show (fun tu : ℂˣ × (ι → ℂ) ↦
      (kummerAffine tu.1⁻¹ (fun a ↦ -(tu.1:ℂ)⁻¹*tu.2 a)).val i j) =
      (fun tu ↦ match i,j with
        | none,none => ((tu.1⁻¹:ℂˣ):ℂ)
        | none,some a => -(tu.1:ℂ)⁻¹*tu.2 a
        | some a,none => 0
        | some a,some b => if a=b then 1 else 0) from funext fun tu ↦ congrFun (congrFun (kummerAffine_matrix _ _) i) j]
    cases i with
    | none =>
      cases j with
      | none => exact regular_fst.inv.units_val
      | some a =>
        change Regular (fun tu : ℂˣ × (ι → ℂ) ↦ -(tu.1:ℂ)⁻¹*tu.2 a)
        have hr : Regular (fun tu : ℂˣ × (ι → ℂ) ↦ ((tu.1⁻¹:ℂˣ):ℂ)) := regular_fst.inv.units_val
        simpa only [Units.val_inv_eq_inv_val] using hr.neg.mul (regular_snd.apply a)
    | some a => cases j <;> fun_prop

/-- The true affine parameterization is injective, by its actual first row. -/
theorem kummerAffine_injective :
    Function.Injective (fun tu : ℂˣ × (ι → ℂ) ↦ kummerAffine tu.1 tu.2) := by
  rintro ⟨t,u⟩ ⟨s,v⟩ h
  have hm := congrArg Units.val h
  rw [kummerAffine_matrix,kummerAffine_matrix] at hm
  apply Prod.ext
  · apply Units.ext
    exact congrFun (congrFun hm none) none
  · funext i
    exact congrFun (congrFun hm none) (some i)

/-- Zariski dimension of the actual MT group, not vector-space dimension of an
assumed kernel. Its regular injective parameterization and the proved exact group
identification supply every geometric dimension input. -/
theorem kummerComputedMHS_mt_zdim (L : ι → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L)) :
    zdim ((kummerComputedMHS L).mt : Set (GL (Option ι) ℂ))=1+Fintype.card ι := by
  rw [kummerMTGroup_eq_affine L hL,
    kummerAffine_regular.zdim_range_of_injective kummerAffine_injective,
    zdim_univ_prod,zdim_univ_units,zdim_univ_pi_complex,Nat.card_eq_fintype_card]

end Bertrand325
