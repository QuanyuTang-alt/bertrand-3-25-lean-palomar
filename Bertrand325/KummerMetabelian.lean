module

public import Bertrand325.KummerMTDimension
public import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open Matrix OAI.NumberTheory.Transcendence.Groups
open scoped commutatorElement
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Actual Tate-by-translation group multiplication. -/
theorem kummerAffine_mul (t s : ℂˣ) (u v : ι → ℂ) :
    kummerAffine t u*kummerAffine s v=kummerAffine (t*s) (fun i ↦ (t:ℂ)*v i+u i) := by
  apply Units.ext
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  simp only [Units.val_mul]
  rw [← Matrix.mulVec_mulVec]
  simp_rw [kummerAffine_mulVec]
  funext j
  cases j with
  | some i => rfl
  | none =>
    change (t:ℂ)*((s:ℂ)*w none+∑ i, v i*w (some i))+∑ i, u i*w (some i)=
      ((t*s:ℂˣ):ℂ)*w none+∑ i, ((t:ℂ)*v i+u i)*w (some i)
    simp only [Units.val_mul,add_mul,Finset.sum_add_distrib]
    simp_rw [mul_assoc (t:ℂ)]
    rw [← Finset.mul_sum]
    ring

/-- The actual unipotent subgroup, rather than an assumed kernel. -/
def kummerAffineTranslationSubgroup : Subgroup (GL (Option ι) ℂ) where
  carrier := Set.range (kummerAffine (1:ℂˣ) (ι:=ι))
  one_mem' := by
    refine ⟨0,?_⟩
    apply Units.ext
    rw [kummerAffine_matrix]
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]
  mul_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    refine ⟨u+v,?_⟩
    rw [kummerAffine_mul]
    congr 1
    · simp
    · funext i
      simp [add_comm]
  inv_mem' := by
    rintro _ ⟨u,rfl⟩
    refine ⟨-u,?_⟩
    rw [kummerAffine_inv]
    simp only [inv_one,Units.val_one,inv_one,neg_mul,one_mul]
    congr 1

/-- Actual translations commute. -/
theorem kummerAffineTranslation_commute (g h : GL (Option ι) ℂ)
    (hg : g ∈ kummerAffineTranslationSubgroup (ι:=ι))
    (hh : h ∈ kummerAffineTranslationSubgroup (ι:=ι)) : g*h=h*g := by
  obtain ⟨u,rfl⟩ := hg
  obtain ⟨v,rfl⟩ := hh
  rw [kummerAffine_mul,kummerAffine_mul]
  simp [add_comm]

/-- Every commutator of actual affine elements is a translation. -/
theorem kummerAffine_commutator_mem (t s : ℂˣ) (u v : ι → ℂ) :
    ⁅kummerAffine t u,kummerAffine s v⁆ ∈ kummerAffineTranslationSubgroup (ι:=ι) := by
  rw [commutatorElement_def]
  simp_rw [kummerAffine_inv,kummerAffine_mul]
  have he : t*s*t⁻¹*s⁻¹=1 := by
    rw [mul_assoc t s t⁻¹,mul_comm s t⁻¹,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel]
  rw [he]
  exact Set.mem_range_self _

/-- Every first commutator in the actual MT group is an actual translation,
without a solvable-group assumption. -/
theorem kummerComputedMHS_commutator_le (L : ι → ℂ) :
    ⁅(kummerComputedMHS L).mt,(kummerComputedMHS L).mt⁆ ≤ kummerAffineTranslationSubgroup (ι:=ι) := by
  apply Subgroup.commutator_le.mpr
  intro g hg h hh
  obtain ⟨t,u,ht,he⟩ := (kummerComputedMHS_mt_group_affine L g hg).2
  obtain ⟨s,v,hs,hf⟩ := (kummerComputedMHS_mt_group_affine L h hh).2
  have eg : g=kummerAffine (Units.mk0 t ht) u := by
    apply Units.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro w
    rw [kummerAffine_mulVec]
    funext j
    cases j with
    | none => exact he w
    | some i => exact (kummerComputedMHS_mt_group_affine L g hg).1 w i
  have eh : h=kummerAffine (Units.mk0 s hs) v := by
    apply Units.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro w
    rw [kummerAffine_mulVec]
    funext j
    cases j with
    | none => exact hf w
    | some i => exact (kummerComputedMHS_mt_group_affine L h hh).1 w i
  rw [eg,eh]
  exact kummerAffine_commutator_mem _ _ _ _

/-- The actual Kummer MT group is metabelian; this is derived from its real
matrix action, not supplied as a reductivity or unipotent-radical hypothesis. -/
theorem kummerComputedMHS_double_commutator (L : ι → ℂ) :
    ⁅⁅(kummerComputedMHS L).mt,(kummerComputedMHS L).mt⁆,
      ⁅(kummerComputedMHS L).mt,(kummerComputedMHS L).mt⁆⁆=⊥ := by
  apply bot_unique
  apply Subgroup.commutator_le.mpr
  intro g hg h hh
  apply Subgroup.mem_bot.mpr
  rw [commutatorElement_eq_one_iff_mul_comm]
  exact kummerAffineTranslation_commute g h (kummerComputedMHS_commutator_le L hg)
    (kummerComputedMHS_commutator_le L hh)

end Bertrand325
