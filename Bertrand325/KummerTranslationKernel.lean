module

public import Bertrand325.KummerMHS
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Scalar
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open Matrix OAI.NumberTheory.Transcendence.Groups
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Actual additive translation acting on the rational Tate/path coordinate
representation, with all original paths fixed. -/
def kummerTranslationEquiv (u : ι → ℂ) : (Option ι → ℂ) ≃ₗ[ℂ] (Option ι → ℂ) where
  toFun v := v+(∑ i, u i*v (some i)) • Pi.single none 1
  invFun v := v-(∑ i, u i*v (some i)) • Pi.single none 1
  left_inv v := by
    funext j
    cases j <;> simp [Pi.single_apply]
  right_inv v := by
    funext j
    cases j <;> simp [Pi.single_apply]
  map_add' v w := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,add_smul]
    abel
  map_smul' c v := by
    simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm _ c,← Finset.mul_sum]
    simp only [mul_smul,smul_add]
    rfl

/-- The actual translation as an invertible matrix in the source representation. -/
def kummerTranslation (u : ι → ℂ) : GL (Option ι) ℂ := glLinear.symm (kummerTranslationEquiv u)

theorem kummerTranslation_mulVec (u : ι → ℂ) (v : Option ι → ℂ) :
    (kummerTranslation u).val *ᵥ v = v+(∑ i, u i*v (some i)) • Pi.single none 1 := by
  have h := glLinear_apply (kummerTranslation u) v
  rw [kummerTranslation,glLinear.apply_symm_apply] at h
  exact h.symm

theorem kummerTranslation_mul (u v : ι → ℂ) :
    kummerTranslation (u+v) = kummerTranslation u*kummerTranslation v := by
  apply Units.ext
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  simp only [Units.val_mul]
  rw [← Matrix.mulVec_mulVec]
  simp_rw [kummerTranslation_mulVec]
  funext j
  cases j <;> simp [Pi.single_apply,Finset.sum_add_distrib,add_mul] <;> ring

@[simp] theorem kummerTranslation_zero : kummerTranslation (0:ι → ℂ)=1 := by
  apply Units.ext
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [kummerTranslation_mulVec]
  simp

theorem kummerTranslation_injective : Function.Injective (kummerTranslation (ι:=ι)) := by
  intro u v huv
  funext i
  have h := congrArg (fun g : GL (Option ι) ℂ ↦ (g.val *ᵥ Pi.single (some i) 1) none) huv
  simp only [kummerTranslation_mulVec] at h
  simpa [Pi.single_apply] using h

/-- The real translation kernel of the actual rational-algebraic MT group,
not an abstract vector subgroup given as an input. -/
def kummerMTTranslationKernel (L : ι → ℂ) : AddSubgroup (ι → ℂ) where
  carrier := {u | kummerTranslation u ∈ (kummerComputedMHS L).mt}
  zero_mem' := by
    change kummerTranslation (0:ι → ℂ) ∈ (kummerComputedMHS L).mt
    rw [kummerTranslation_zero]
    exact Subgroup.one_mem _
  add_mem' := by
    intro u v hu hv
    change kummerTranslation (u+v) ∈ (kummerComputedMHS L).mt
    rw [kummerTranslation_mul]
    exact Subgroup.mul_mem _ hu hv
  neg_mem' := by
    intro u hu
    have he : kummerTranslation (-u)=(kummerTranslation u)⁻¹ := by
      apply mul_right_cancel (b := kummerTranslation u)
      rw [← kummerTranslation_mul,neg_add_cancel,kummerTranslation_zero,inv_mul_cancel]
    change kummerTranslation (-u) ∈ (kummerComputedMHS L).mt
    rw [he]
    exact Subgroup.inv_mem _ hu

/-- Actual translation matrix entries, including both the Tate and path blocks. -/
theorem kummerTranslation_matrix (u : ι → ℂ) :
    (kummerTranslation u).val = fun i j : Option ι ↦
      match i,j with
      | none,none => 1
      | none,some a => u a
      | some a,none => 0
      | some a,some b => if a=b then 1 else 0 := by
  apply Matrix.ext
  intro i j
  have hcol : ((kummerTranslation u).val *ᵥ Pi.single j 1) i = (kummerTranslation u).val i j := by
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [← hcol,kummerTranslation_mulVec]
  cases i <;> cases j <;> simp [Pi.single_apply,eq_comm]

/-- The translation parameterization is genuinely a regular morphism into GL;
its inverse entries are computed from negative parameters. -/
theorem kummerTranslation_regular : Regular (kummerTranslation (ι:=ι)) := by
  apply regular_units_iff.mpr
  constructor
  · apply regular_matrix
    intro i j
    rw [show (fun u : ι → ℂ ↦ (kummerTranslation u).val i j) =
      (fun u ↦ (match i,j with
        | none,none => (1:ℂ)
        | none,some a => u a
        | some a,none => 0
        | some a,some b => if a=b then 1 else 0)) from funext fun u ↦ congrFun (congrFun (kummerTranslation_matrix u) i) j]
    cases i <;> cases j <;> fun_prop
  · have hi (u : ι → ℂ) : (kummerTranslation u)⁻¹=kummerTranslation (-u) := by
      apply mul_left_cancel (a := kummerTranslation u)
      rw [mul_inv_cancel,← kummerTranslation_mul,add_neg_cancel,kummerTranslation_zero]
    apply regular_matrix
    intro i j
    simp only [hi]
    have hp : Regular (fun u : ι → ℂ ↦ (kummerTranslation (-u)).val i j) := by
      rw [show (fun u : ι → ℂ ↦ (kummerTranslation (-u)).val i j) =
        (fun u ↦ (match i,j with
          | none,none => (1:ℂ)
          | none,some a => -u a
          | some a,none => 0
          | some a,some b => if a=b then 1 else 0)) from funext fun u ↦ congrFun (congrFun (kummerTranslation_matrix (-u)) i) j]
      cases i <;> cases j <;> fun_prop
    exact hp

/-- The actual MT translation kernel is Zariski closed, by the true regular
matrix parameterization and rational-algebraic closure definition of MT. -/
theorem kummerMTTranslationKernel_zClosed (L : ι → ℂ) :
    ZClosed (kummerMTTranslationKernel L : Set (ι → ℂ)) :=
  (kummerComputedMHS L).zClosed_mt.preimage kummerTranslation_regular

/-- The actual kernel is a complex vector subgroup, with scalar closure proved
from its actual Zariski closedness rather than assumed. -/
def kummerMTTranslationSpace (L : ι → ℂ) : Submodule ℂ (ι → ℂ) :=
  (kummerMTTranslationKernel_zClosed L).toSubmodule

/-- Actual translation matrices commute with every field automorphism. -/
theorem kummerTranslation_twist (σ : GalC) (u : ι → ℂ) :
    twist σ (kummerTranslation u) = kummerTranslation (fun i ↦ σ (u i)) := by
  apply Units.ext
  have he : (twist σ (kummerTranslation u)).val = twist σ (kummerTranslation u).val :=
    twist_gl_val σ (kummerTranslation u)
  rw [he,kummerTranslation_matrix,kummerTranslation_matrix]
  ext i j
  change σ (match i,j with
    | none,none => (1:ℂ)
    | none,some a => u a
    | some a,none => 0
    | some a,some b => if a=b then 1 else 0) = _
  cases i <;> cases j <;> simp [apply_ite]

/-- The actual translation kernel is defined over ℚ, inherited from the
actual rational-algebraic MT group through the proved translation formula. -/
theorem kummerMTTranslationSpace_definedOver (L : ι → ℂ) :
    DefinedOver ℚ (SetLike.coe (kummerMTTranslationSpace L)) := by
  intro σ hσ u hu
  change kummerTranslation (fun i ↦ σ (u i)) ∈ (kummerComputedMHS L).mt
  rw [← kummerTranslation_twist]
  exact (kummerComputedMHS L).definedOver_mt σ hσ hu

/-- The actual weight -1 Hodge-torus element is the reflection with first
row (-1,-2L/θ), and belongs to the true MT group. -/
def kummerReflection (L : ι → ℂ) : GL (Option ι) ℂ :=
  (kummerComputedMHS L).action ((-1:ℂˣ),1)

theorem kummerReflection_matrix (L : ι → ℂ) :
    (kummerReflection L).val = fun i j : Option ι ↦
      match i,j with
      | none,none => -1
      | none,some a => -2*(L a/theta)
      | some a,none => 0
      | some a,some b => if a=b then 1 else 0 := by
  rw [kummerReflection,kummerComputedMHS_action_matrix]
  ext i j
  cases i <;> cases j <;> simp [hodgeChar_apply] <;> ring

/-- Product of two actual reflections is a translation by their difference.
This computes the actual MT kernel element used for rational descent. -/
theorem kummerReflection_twist_product (L : ι → ℂ) (σ : GalC) :
    kummerReflection L * twist σ (kummerReflection L) =
      kummerTranslation (fun i ↦ 2*(σ (L i/theta)-L i/theta)) := by
  let A := (kummerReflection L).val
  let B := (twist σ (kummerReflection L)).val
  have hA : A = fun i j : Option ι ↦ match i,j with
    | none,none => (-1:ℂ)
    | none,some a => -2*(L a/theta)
    | some a,none => 0
    | some a,some b => if a=b then 1 else 0 := kummerReflection_matrix L
  have hB : B = twist σ A := twist_gl_val ..
  apply Units.ext
  simp only [Units.val_mul]
  ext i j
  change (A*B) i j = (kummerTranslation _).val i j
  have hm : (A*B) i j = ∑ k, A i k*B k j := Matrix.mul_apply ..
  have hBt (k l : Option ι) : B k l = σ (A k l) := by
    rw [hB]
    rfl
  rw [hm]
  simp_rw [hBt]
  rw [hA,kummerTranslation_matrix,Fintype.sum_option]
  cases i <;> cases j <;> simp [apply_ite,eq_comm,map_ofNat] <;> ring

/-- Every Galois displacement of the actual vector L/θ lies in the actual
MT translation space. This is derived from genuine Hodge elements and rational
MT descent, not from an assumed full translation kernel. -/
theorem kummerGalois_displacement_mem (L : ι → ℂ) (σ : GalC) :
    (fun i ↦ σ (L i/theta)-L i/theta) ∈ kummerMTTranslationSpace L := by
  have h : (fun i ↦ 2*(σ (L i/theta)-L i/theta)) ∈ kummerMTTranslationSpace L := by
    change kummerTranslation (fun i ↦ 2*(σ (L i/theta)-L i/theta)) ∈ (kummerComputedMHS L).mt
    rw [← kummerReflection_twist_product]
    apply Subgroup.mul_mem
    · exact (kummerComputedMHS L).action_mem_mt _
    · exact (kummerComputedMHS L).definedOver_mt σ (fun x ↦ map_ratCast σ.toRingHom x)
        ((kummerComputedMHS L).action_mem_mt _)
  have hs := (kummerMTTranslationSpace L).smul_mem (1/2:ℂ) h
  have he : (1/2:ℂ) • (fun i ↦ 2*(σ (L i/theta)-L i/theta)) =
      (fun i ↦ σ (L i/theta)-L i/theta) := by
    funext i
    change (1/2:ℂ)*(2*(σ (L i/theta)-L i/theta))=σ (L i/theta)-L i/theta
    ring
  exact he ▸ hs

/-- A rational functional annihilating the actual translation space produces
a rational relation among θ and L: all its Galois displacements vanish. -/
theorem kummer_annihilator_rational_value (L : ι → ℂ) (β : ι → ℚ)
    (hβ : (fun i ↦ (β i : ℂ)) ∈ dotPerp (kummerMTTranslationSpace L)) :
    ∃ a : ℚ, ∑ i, (β i : ℂ)*(L i/theta)=(a:ℂ) := by
  suffices h : IsRationalPoint ℚ (∑ i, (β i : ℂ)*(L i/theta)) by
    obtain ⟨a,ha⟩ := (isRationalPoint_iff (K:=ℚ)).mp h
    exact ⟨a,ha.symm⟩
  intro σ hσ
  have hd := mem_dotPerp.mp hβ (fun i ↦ σ (L i/theta)-L i/theta)
    (kummerGalois_displacement_mem L σ)
  have hb (i : ι) : σ (β i : ℂ)=(β i : ℂ) := map_ratCast σ.toRingHom (β i)
  change ∑ i, (β i : ℂ)*(σ (L i/theta)-L i/theta)=0 at hd
  change σ (∑ i, (β i : ℂ)*(L i/theta))=∑ i, (β i : ℂ)*(L i/theta)
  simp only [map_sum,map_mul,hb]
  have he : (∑ i, (β i : ℂ)*σ (L i/theta))-(∑ i, (β i : ℂ)*(L i/theta))=0 := by
    simpa only [mul_sub,Finset.sum_sub_distrib] using hd
  exact sub_eq_zero.mp he

/-- No nonzero rational functional annihilates the actual MT translation
space, under exactly the manuscript's rational independence premise. -/
theorem kummer_no_rational_annihilator (L : ι → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L)) (β : ι → ℚ)
    (hβ : (fun i ↦ (β i : ℂ)) ∈ dotPerp (kummerMTTranslationSpace L)) : β=0 := by
  obtain ⟨a,ha⟩ := kummer_annihilator_rational_value L β hβ
  have hsum : ∑ i, (β i : ℂ)*L i=(a:ℂ)*theta := by
    have he := congrArg (fun z : ℂ ↦ z*theta) ha
    rw [Finset.sum_mul] at he
    have hc (i : ι) : (β i : ℂ)*(L i/theta)*theta=(β i : ℂ)*L i := by
      rw [mul_assoc,div_mul_cancel₀ _ theta_ne_zero]
    simpa only [hc] using he
  have hrel : (-a:ℂ)*theta+∑ i, (β i : ℂ)*L i=0 := by rw [hsum]; ring
  have hz := kummerMerged_no_rational_firstRow_kernel L hL (Option.elim' (-a) β)
    (by simpa only [Option.elim'_none,Option.elim'_some,Rat.cast_neg] using hrel)
  funext i
  exact congrFun hz (some i)

/-- The entire actual MT translation kernel is Ga^r. Rational descent of its
annihilator and genuine Galois displacement elements prove the reverse inclusion;
no full-kernel or rank hypothesis is assumed. -/
theorem kummerMTTranslationSpace_eq_top (L : ι → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L)) :
    kummerMTTranslationSpace L = ⊤ := by
  let S := kummerMTTranslationSpace L
  have hq := (kummerMTTranslationSpace_definedOver L).dotPerp
  have hp : dotPerp S=⊥ := by
    rw [← hq.span_rat]
    apply Submodule.span_eq_bot.mpr
    intro v hv
    obtain ⟨β,hβ⟩ : ∃ β : ι → ℚ, (fun i ↦ (β i : ℂ))=v := by
      have he := (isRationalPoint_pi_iff.mp hv.2)
      choose β hβ using fun i ↦ isRationalPoint_iff.mp (he i)
      exact ⟨β,funext hβ⟩
    have hz := kummer_no_rational_annihilator L hL β (hβ ▸ hv.1)
    rw [← hβ,hz]
    funext i
    simp
  have hd := dotPerp_dotPerp S
  rw [hp,dotPerp_bot] at hd
  exact hd.symm

/-- All actual translation matrices belong to the actual MT group. -/
theorem kummer_all_translations_mem_mt (L : ι → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L)) (u : ι → ℂ) :
    kummerTranslation u ∈ (kummerComputedMHS L).mt := by
  have h : u ∈ kummerMTTranslationSpace L := by rw [kummerMTTranslationSpace_eq_top L hL]; trivial
  exact h

/-- Every affine Tate-by-translation automorphism in the actual source
representation, with its genuine inverse. -/
def kummerAffineEquiv (t : ℂˣ) (u : ι → ℂ) : (Option ι → ℂ) ≃ₗ[ℂ] (Option ι → ℂ) where
  toFun v := Option.elim' ((t:ℂ)*v none+∑ i, u i*v (some i)) (fun i ↦ v (some i))
  invFun v := Option.elim' ((v none-∑ i, u i*v (some i))/(t:ℂ)) (fun i ↦ v (some i))
  left_inv v := by
    funext j
    cases j with
    | none =>
      simp only [Option.elim'_none,Option.elim'_some]
      rw [add_sub_cancel_right,mul_div_cancel_left₀ _ t.ne_zero]
    | some i => rfl
  right_inv v := by
    funext j
    cases j with
    | none =>
      simp only [Option.elim'_none,Option.elim'_some]
      rw [mul_div_cancel₀ _ t.ne_zero]
      ring
    | some i => rfl
  map_add' v w := by
    funext j
    cases j with
    | none => simp only [Option.elim'_none,Pi.add_apply,mul_add,Finset.sum_add_distrib]; ring
    | some i => rfl
  map_smul' c v := by
    funext j
    cases j with
    | none =>
      simp only [Option.elim'_none,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,Finset.mul_sum]
      simp_rw [mul_left_comm (u _) c]
      ring
    | some i => rfl

def kummerAffine (t : ℂˣ) (u : ι → ℂ) : GL (Option ι) ℂ := glLinear.symm (kummerAffineEquiv t u)

theorem kummerAffine_mulVec (t : ℂˣ) (u : ι → ℂ) (v : Option ι → ℂ) :
    (kummerAffine t u).val *ᵥ v = Option.elim' ((t:ℂ)*v none+∑ i, u i*v (some i)) (fun i ↦ v (some i)) := by
  have h := glLinear_apply (kummerAffine t u) v
  rw [kummerAffine,glLinear.apply_symm_apply] at h
  exact h.symm

/-- All affine elements belong to the actual MT group: combine its actual
Tate surjectivity with the proved full translation kernel. -/
theorem kummerAffine_mem_mt (L : ι → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L)) (t : ℂˣ) (u : ι → ℂ) :
    kummerAffine t u ∈ (kummerComputedMHS L).mt := by
  obtain ⟨g,hg,hgt⟩ := kummerComputedMHS_mt_tate_surjective L t
  let w := fun i ↦ g.val none (some i)
  have he : kummerTranslation (u-w)*g = kummerAffine t u := by
    apply Units.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [Units.val_mul]
    rw [← Matrix.mulVec_mulVec,kummerTranslation_mulVec,kummerAffine_mulVec]
    have hp := (kummerComputedMHS_mt_group_affine L g hg).1 v
    funext j
    cases j with
    | some i => simpa using hp i
    | none =>
      have hm : (g.val *ᵥ v) none=g.val none none*v none+∑ i, g.val none (some i)*v (some i) := by
        simp only [Matrix.mulVec,dotProduct,Fintype.sum_option]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,mul_one,Option.elim'_none]
      rw [hm,hgt]
      simp_rw [hp]
      dsimp [w]
      rw [show ∑ i, (u i-g.val none (some i))*v (some i) =
        (∑ i, u i*v (some i))-(∑ i, g.val none (some i)*v (some i)) by simp only [sub_mul,Finset.sum_sub_distrib]]
      ring
  rw [← he]
  exact Subgroup.mul_mem _ (kummer_all_translations_mem_mt L hL _) hg

/-- Exact identification of the actual MT group with the full affine group,
with no MT-dimension or translation-kernel hypothesis. -/
theorem kummerMTGroup_eq_affine (L : ι → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L)) :
    (kummerComputedMHS L).mt = Set.range (fun tu : ℂˣ × (ι → ℂ) ↦ kummerAffine tu.1 tu.2) := by
  apply Set.ext
  intro g
  constructor
  · intro hg
    obtain ⟨t,u,ht,he⟩ := (kummerComputedMHS_mt_group_affine L g hg).2
    refine ⟨(Units.mk0 t ht,u),?_⟩
    apply Units.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [kummerAffine_mulVec]
    funext j
    cases j with
    | none => exact (he v).symm
    | some i => exact ((kummerComputedMHS_mt_group_affine L g hg).1 v i).symm
  · rintro ⟨⟨t,u⟩,rfl⟩
    exact kummerAffine_mem_mt L hL t u

end Bertrand325
