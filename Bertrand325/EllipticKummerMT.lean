module

public import Bertrand325.EllipticPureMTDimension
public import Bertrand325.KummerMetabelian
public import OAI.NumberTheory.Transcendence.Groups.Group.Image
import Mathlib.GroupTheory.Commutator.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace Bertrand325
open Matrix OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open scoped commutatorElement
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The actual mixed MT group in its faithful direct-sum block coordinates.
It is the rational-algebraic closure of the genuine simultaneous Hodge action. -/
def ellipticKummerMTGroup (τ : ι → UpperHalfPlane) (L : κ → ℂ) :
    Subgroup ((ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ) :=
  zSubgroupClosureOver ℚ (Set.range (fun t : HT ↦
    (fun i ↦ (ellipticComputedMHS (τ i)).action t,(kummerComputedMHS L).action t)))

omit [DecidableEq ι] in
/-- The actual mixed MT group surjects to the computed pure MT group. -/
theorem ellipticKummerMTGroup_map_pure (τ : ι → UpperHalfPlane) (L : κ → ℂ) :
    (ellipticKummerMTGroup τ L).map (MonoidHom.fst _ _)=ellipticPureMTGroup τ := by
  let f := MonoidHom.fst (ι → GL (Fin 2) ℂ) (GL (Option κ) ℂ)
  change (ellipticKummerMTGroup τ L).map f = _
  have hf : Regular f := regular_fst
  have he : EquivariantOver ℚ f := fun _ _ _ ↦ rfl
  unfold ellipticKummerMTGroup ellipticPureMTGroup
  rw [hf.map_zSubgroupClosureOver he, ← Set.range_comp']
  rfl

omit [DecidableEq ι] in
/-- The actual mixed MT group surjects to the computed Kummer MT group. -/
theorem ellipticKummerMTGroup_map_log (τ : ι → UpperHalfPlane) (L : κ → ℂ) :
    (ellipticKummerMTGroup τ L).map (MonoidHom.snd _ _)=(kummerComputedMHS L).mt := by
  let f := MonoidHom.snd (ι → GL (Fin 2) ℂ) (GL (Option κ) ℂ)
  change (ellipticKummerMTGroup τ L).map f = _
  have hf : Regular f := regular_snd
  have he : EquivariantOver ℚ f := fun _ _ _ ↦ rfl
  unfold ellipticKummerMTGroup MHS.mt
  rw [hf.map_zSubgroupClosureOver he, ← Set.range_comp']
  rfl

omit [DecidableEq ι] in
/-- Every actual mixed element has its Kummer component in the actual group. -/
theorem ellipticKummerMTGroup_log_mem (τ : ι → UpperHalfPlane) (L : κ → ℂ)
    (g : (ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ) (hg : g ∈ ellipticKummerMTGroup τ L) :
    g.2 ∈ (kummerComputedMHS L).mt := by
  rw [← ellipticKummerMTGroup_map_log τ L]
  exact Subgroup.mem_map.mpr ⟨g,hg,rfl⟩

omit [DecidableEq ι] in
/-- Every actual mixed element has its pure component in the actual pure group. -/
theorem ellipticKummerMTGroup_pure_mem (τ : ι → UpperHalfPlane) (L : κ → ℂ)
    (g : (ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ) (hg : g ∈ ellipticKummerMTGroup τ L) :
    g.1 ∈ ellipticPureMTGroup τ := by
  rw [← ellipticKummerMTGroup_map_pure τ L]
  exact Subgroup.mem_map.mpr ⟨g,hg,rfl⟩

omit [DecidableEq ι] in
/-- The actual full SL2 product is perfect. -/
theorem ellipticSpecial_perfect :
    ⁅OAI.NumberTheory.Transcendence.MixedTate.Plane.special ι,
      OAI.NumberTheory.Transcendence.MixedTate.Plane.special ι⁆ =
      OAI.NumberTheory.Transcendence.MixedTate.Plane.special ι := by
  have e : commutator (SpecialLinearGroup (Fin 2) ℂ)=⊤ :=
    SL2.commutator_eq_top (a:=2) (by norm_num) (by norm_num)
  rw [commutator_def] at e
  unfold OAI.NumberTheory.Transcendence.MixedTate.Plane.special
  simp only [Subgroup.commutator_pi_pi_of_finite,MonoidHom.range_eq_map,
    ← Subgroup.map_commutator,e]

omit [DecidableEq ι] in
/-- Every second commutator in the actual mixed group has trivial Kummer
component, from the proved real metabelian Kummer action. -/
theorem ellipticKummerMTGroup_double_comm_log (τ : ι → UpperHalfPlane) (L : κ → ℂ)
    (g : (ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ)
    (hg : g ∈ ⁅⁅ellipticKummerMTGroup τ L,ellipticKummerMTGroup τ L⁆,
      ⁅ellipticKummerMTGroup τ L,ellipticKummerMTGroup τ L⁆⁆) : g.2=1 := by
  have hm : g.2 ∈ (⁅⁅ellipticKummerMTGroup τ L,ellipticKummerMTGroup τ L⁆,
      ⁅ellipticKummerMTGroup τ L,ellipticKummerMTGroup τ L⁆⁆).map (MonoidHom.snd _ _) :=
    Subgroup.mem_map.mpr ⟨g,hg,rfl⟩
  rw [Subgroup.map_commutator,Subgroup.map_commutator,ellipticKummerMTGroup_map_log,
    kummerComputedMHS_double_commutator] at hm
  exact Subgroup.mem_bot.mp hm

omit [DecidableEq ι] in
/-- Every independent pure SL2 motion occurs in the actual mixed group with
Kummer component identically one. No unipotent-radical hypothesis is used. -/
theorem ellipticKummerMTGroup_special_mem (τ : ι → UpperHalfPlane) (L : κ → ℂ)
    (ht : ∀ i, Transcendental ℚ (τ i:ℂ))
    (hno : ∀ i j, i≠j → ∀ a b c d : ℚ, c≠0 ∨ d≠0 →
      (a:ℂ)*(τ i:ℂ)+b≠((c:ℂ)*(τ i:ℂ)+d)*(τ j:ℂ))
    (g : ι → GL (Fin 2) ℂ)
    (hg : g ∈ OAI.NumberTheory.Transcendence.MixedTate.Plane.special ι) :
    (g,1) ∈ ellipticKummerMTGroup τ L := by
  have hs := ellipticPureMTGroup_special_le τ ht hno
  have hi : OAI.NumberTheory.Transcendence.MixedTate.Plane.special ι ≤
      (⁅⁅ellipticKummerMTGroup τ L,ellipticKummerMTGroup τ L⁆,
        ⁅ellipticKummerMTGroup τ L,ellipticKummerMTGroup τ L⁆⁆).map (MonoidHom.fst _ _) := by
    rw [Subgroup.map_commutator,Subgroup.map_commutator,ellipticKummerMTGroup_map_pure]
    have hfirst : OAI.NumberTheory.Transcendence.MixedTate.Plane.special ι ≤
        ⁅ellipticPureMTGroup τ,ellipticPureMTGroup τ⁆ :=
      (ellipticSpecial_perfect (ι:=ι)) ▸ Subgroup.commutator_mono hs hs
    exact (ellipticSpecial_perfect (ι:=ι)) ▸ Subgroup.commutator_mono hfirst hfirst
  obtain ⟨h,hh,he⟩ := Subgroup.mem_map.mp (hi hg)
  have hl := ellipticKummerMTGroup_double_comm_log τ L h hh
  have hm : h ∈ ellipticKummerMTGroup τ L := by
    have hfirst := Subgroup.commutator_le_of_le
      (le_refl (ellipticKummerMTGroup τ L)) (le_refl (ellipticKummerMTGroup τ L))
    exact Subgroup.commutator_le_of_le hfirst hfirst hh
  have hp : h=(g,1) := Prod.ext he hl
  exact hp ▸ hm

/-- The affine Kummer block has its Tate multiplier as determinant. -/
theorem kummerAffine_det (s : ℂˣ) (u : κ → ℂ) :
    (kummerAffine s u).val.det = (s : ℂ) := by
  let e : Option κ ≃ PUnit.{1} ⊕ κ :=
    (Equiv.optionEquivSumPUnit κ).trans (Equiv.sumComm κ PUnit)
  let A : Matrix PUnit.{1} PUnit.{1} ℂ := Matrix.of fun _ _ ↦ (s : ℂ)
  let B : Matrix PUnit.{1} κ ℂ := Matrix.of fun _ ↦ u
  have h : (kummerAffine s u).val.submatrix e.symm e.symm =
      fromBlocks A B 0 1 := by
    ext (i | i) (j | j) <;> simp [A, B, e, submatrix, kummerAffine_matrix, Matrix.one_apply]
  rw [← Matrix.det_submatrix_equiv_self e.symm, h, Matrix.det_fromBlocks_zero₂₁]
  simp [A, Matrix.det_unique]

/-- The Kummer Hodge action has character (-1,-1) on its determinant. -/
theorem kummerComputedMHS_action_det (L : κ → ℂ) (t : HT) :
    ((kummerComputedMHS L).action t).val.det = (t.1 : ℂ)⁻¹ * (t.2 : ℂ)⁻¹ := by
  let s := t.1⁻¹ * t.2⁻¹
  have hs : (s : ℂ) = hodgeChar (-1, -1) t := by
    simp [s, hodgeChar_apply, Units.val_inv_eq_inv_val]
  let u := fun a ↦ (hodgeChar (-1, -1) t - 1) * L a / theta
  have h : (kummerComputedMHS L).action t = kummerAffine s u := by
    apply Units.ext
    rw [kummerComputedMHS_action_matrix, kummerAffine_matrix]
    ext (i | i) (j | j) <;> simp [hs, u]
  rw [h, kummerAffine_det]
  simp [s, Units.val_inv_eq_inv_val]

omit [Fintype ι] [DecidableEq ι] in
/-- The elliptic determinant and the Kummer Tate character agree on the
whole rational closure, as they already agree on every Hodge element. -/
theorem ellipticKummerMTGroup_det_equal (τ : ι → UpperHalfPlane) (L : κ → ℂ)
    (g : (ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ) (hg : g ∈ ellipticKummerMTGroup τ L)
    (i : ι) : (g.1 i).val.det = g.2.val.det := by
  let G : Subgroup ((ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ) := {
    carrier := {g | (g.1 i).val.det = g.2.val.det}
    one_mem' := by
      change ((1 : GL (Fin 2) ℂ).val).det = ((1 : GL (Option κ) ℂ).val).det
      simp
    mul_mem' := by
      intro a b ha hb
      change (a.1 i).val.det = a.2.val.det at ha
      change (b.1 i).val.det = b.2.val.det at hb
      change ((a.1 i * b.1 i).val).det = (a.2 * b.2).val.det
      simp only [Units.val_mul, Matrix.det_mul]
      rw [ha, hb]
    inv_mem' := by
      intro a ha
      have h : (a.1 i).det = a.2.det := Units.ext ha
      exact congrArg (fun d : ℂˣ ↦ (d⁻¹).val) h }
  have hcl : ZClosed (G : Set ((ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ)) :=
    (regular_fst.apply i).units_val.matrix_det.zClosed_eq regular_snd.units_val.matrix_det
  have hrat : DefinedOver ℚ (G : Set ((ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ)) := by
    intro σ _ a ha
    change (a.1 i).val.det = a.2.val.det at ha
    change (twist σ (a.1 i)).val.det = (twist σ a.2).val.det
    rw [show (twist σ (a.1 i)).val = twist σ (a.1 i).val from twist_gl_val σ (a.1 i),
      show (twist σ a.2).val = twist σ a.2.val from twist_gl_val σ a.2,
      ← twist_matrix_det, ← twist_matrix_det, ha]
  have hle : ellipticKummerMTGroup τ L ≤ G := by
    apply zSubgroupClosureOver_minimal _ hcl hrat
    rintro _ ⟨t, rfl⟩
    change ((ellipticComputedMHS (τ i)).action t).val.det =
      ((kummerComputedMHS L).action t).val.det
    rw [ellipticComputedMHS_action_det, kummerComputedMHS_action_det]
  exact hle hg

/-- Every Kummer translation occurs with identity elliptic blocks. -/
theorem ellipticKummerMTGroup_translation_mem (τ : ι → UpperHalfPlane) (L : κ → ℂ)
    (ht : ∀ i, Transcendental ℚ (τ i : ℂ))
    (hno : ∀ i j, i ≠ j → ∀ a b c d : ℚ, c ≠ 0 ∨ d ≠ 0 →
      (a : ℂ) * (τ i : ℂ) + b ≠ ((c : ℂ) * (τ i : ℂ) + d) * (τ j : ℂ))
    (hL : LinearIndependent ℚ (Option.elim' theta L)) (u : κ → ℂ) :
    (1, kummerAffine 1 u) ∈ ellipticKummerMTGroup τ L := by
  have h : kummerAffine 1 u ∈ (ellipticKummerMTGroup τ L).map (MonoidHom.snd _ _) := by
    rw [ellipticKummerMTGroup_map_log]
    exact kummerAffine_mem_mt L hL 1 u
  obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp h
  change a.2 = kummerAffine 1 u at he
  have hs : a.1 ∈ MixedTate.Plane.special ι := by
    apply MixedTate.Plane.mem_special.mpr
    intro i
    rw [ellipticKummerMTGroup_det_equal τ L a ha i, he, kummerAffine_det, Units.val_one]
  have hp := ellipticKummerMTGroup_special_mem τ L ht hno a.1 hs
  have hm := (ellipticKummerMTGroup τ L).mul_mem ((ellipticKummerMTGroup τ L).inv_mem hp) ha
  change (a.1⁻¹ * a.1, (1 : GL (Option κ) ℂ)⁻¹ * a.2) ∈ ellipticKummerMTGroup τ L at hm
  simpa only [inv_mul_cancel, inv_one, one_mul, he] using hm

/-- The subgroup is the product of elliptic blocks and affine Kummer blocks
subject to equality of their determinant characters. -/
theorem ellipticKummerMTGroup_eq_fiber (τ : ι → UpperHalfPlane) (L : κ → ℂ) (i₀ : ι)
    (ht : ∀ i, Transcendental ℚ (τ i : ℂ))
    (hno : ∀ i j, i ≠ j → ∀ a b c d : ℚ, c ≠ 0 ∨ d ≠ 0 →
      (a : ℂ) * (τ i : ℂ) + b ≠ ((c : ℂ) * (τ i : ℂ) + d) * (τ j : ℂ))
    (hL : LinearIndependent ℚ (Option.elim' theta L)) :
    (ellipticKummerMTGroup τ L : Set ((ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ)) =
      {g | g.1 ∈ ellipticPureMTGroup τ ∧ ∃ u, g.2 = kummerAffine (g.1 i₀).det u} := by
  have hlog (g) (hg : g ∈ ellipticKummerMTGroup τ L) :
      ∃ u, g.2 = kummerAffine (g.1 i₀).det u := by
    have h := ellipticKummerMTGroup_log_mem τ L g hg
    rw [← SetLike.mem_coe, kummerMTGroup_eq_affine L hL] at h
    obtain ⟨⟨s, u⟩, hs⟩ := h
    change kummerAffine s u = g.2 at hs
    have he : (g.1 i₀).det = s := by
      apply Units.ext
      change (g.1 i₀).val.det = (s : ℂ)
      rw [ellipticKummerMTGroup_det_equal τ L g hg i₀, ← hs, kummerAffine_det]
    exact ⟨u, by rw [he, hs]⟩
  ext g
  constructor
  · intro hg
    exact ⟨ellipticKummerMTGroup_pure_mem τ L g hg, hlog g hg⟩
  · rintro ⟨hp, u, hu⟩
    have hg : g.1 ∈ (ellipticKummerMTGroup τ L).map (MonoidHom.fst _ _) := by
      rw [ellipticKummerMTGroup_map_pure]
      exact hp
    obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp hg
    change a.1 = g.1 at he
    obtain ⟨v, hv⟩ := hlog a ha
    have ht' := ellipticKummerMTGroup_translation_mem τ L ht hno hL (u - v)
    have hm := (ellipticKummerMTGroup τ L).mul_mem ht' ha
    have he' : g = (1, kummerAffine 1 (u - v)) * a := by
      apply Prod.ext
      · simpa only [Prod.fst_mul, one_mul] using he.symm
      · change g.2 = kummerAffine 1 (u - v) * a.2
        rw [hu, hv, he, kummerAffine_mul, one_mul]
        congr 1
        funext i
        simp only [Units.val_one, one_mul, Pi.sub_apply]
        abel
    exact he'.symm ▸ hm

private def ellipticKummerFiberChart (i₀ : ι) (p : (ι → GL (Fin 2) ℂ) × (κ → ℂ)) :
    (ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ :=
  (p.1, kummerAffine (p.1 i₀).det p.2)

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 2000000 in
private theorem ellipticKummerFiberChart_regular (i₀ : ι) :
    Regular (ellipticKummerFiberChart (κ := κ) i₀) := by
  have hf : Regular (Prod.fst : (ι → GL (Fin 2) ℂ) × (κ → ℂ) → ι → GL (Fin 2) ℂ) := regular_fst
  have hd : Regular (fun p : (ι → GL (Fin 2) ℂ) × (κ → ℂ) ↦ (p.1 i₀).det) := (hf.apply i₀).gl_det
  have hp : Regular (fun p : (ι → GL (Fin 2) ℂ) × (κ → ℂ) ↦ ((p.1 i₀).det, p.2)) :=
    hd.prodMk regular_snd
  unfold ellipticKummerFiberChart
  apply hf.prodMk
  exact (kummerAffine_regular (ι := κ)).comp
    (f := fun p : (ι → GL (Fin 2) ℂ) × (κ → ℂ) ↦ ((p.1 i₀).det, p.2)) hp

omit [Fintype ι] [DecidableEq ι] in
private theorem ellipticKummerFiberChart_injective (i₀ : ι) :
    Function.Injective (ellipticKummerFiberChart (κ := κ) i₀) := by
  intro p q h
  have hp : p.1 = q.1 := congrArg
    (Prod.fst : (ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ → _) h
  have hk : kummerAffine (p.1 i₀).det p.2 = kummerAffine (q.1 i₀).det q.2 := congrArg
    (Prod.snd : (ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ → _) h
  have hv : ((p.1 i₀).det, p.2) = ((q.1 i₀).det, q.2) := kummerAffine_injective hk
  exact Prod.ext hp (congrArg (Prod.snd : ℂˣ × (κ → ℂ) → _) hv)

set_option maxHeartbeats 400000 in
/-- Zariski dimension of the actual mixed group. The elliptic determinant
fixes the Tate coordinate while the translation entries vary freely. -/
theorem ellipticKummerMTGroup_zdim (τ : ι → UpperHalfPlane) (L : κ → ℂ) (i₀ : ι)
    (ht : ∀ i, Transcendental ℚ (τ i : ℂ))
    (hno : ∀ i j, i ≠ j → ∀ a b c d : ℚ, c ≠ 0 ∨ d ≠ 0 →
      (a : ℂ) * (τ i : ℂ) + b ≠ ((c : ℂ) * (τ i : ℂ) + d) * (τ j : ℂ))
    (hL : LinearIndependent ℚ (Option.elim' theta L)) :
    zdim (ellipticKummerMTGroup τ L : Set ((ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ)) =
      1 + Fintype.card κ + 3 * Fintype.card ι := by
  have : Nonempty ι := ⟨i₀⟩
  let s : Set (ι → GL (Fin 2) ℂ) := ellipticPureMTGroup τ
  let u : Set (κ → ℂ) := Set.univ
  have he : (ellipticKummerMTGroup τ L : Set ((ι → GL (Fin 2) ℂ) × GL (Option κ) ℂ)) =
      ellipticKummerFiberChart i₀ '' (s ×ˢ u) := by
    rw [ellipticKummerMTGroup_eq_fiber τ L i₀ ht hno hL]
    ext g
    constructor
    · rintro ⟨hp, u, hu⟩
      exact ⟨(g.1, u), ⟨hp, Set.mem_univ u⟩, Prod.ext rfl hu.symm⟩
    · rintro ⟨⟨p, u⟩, ⟨hp, -⟩, rfl⟩
      exact ⟨hp, u, rfl⟩
  have himage : zdim (ellipticKummerFiberChart i₀ '' (s ×ˢ u)) = zdim (s ×ˢ u) :=
    (ellipticKummerFiberChart_regular (κ := κ) i₀).zdim_image_of_injective
      (ellipticKummerFiberChart_injective i₀)
  have hs : s.Nonempty := ⟨1, (ellipticPureMTGroup τ).one_mem⟩
  have hu : u.Nonempty := Set.univ_nonempty
  rw [he, himage, zdim_prod hs hu]
  change zdim (ellipticPureMTGroup τ : Set (ι → GL (Fin 2) ℂ)) +
    zdim (Set.univ : Set (κ → ℂ)) = _
  rw [ellipticPureMTGroup_zdim τ ht hno, zdim_univ_pi_complex, Nat.card_eq_fintype_card]
  omega

end Bertrand325
