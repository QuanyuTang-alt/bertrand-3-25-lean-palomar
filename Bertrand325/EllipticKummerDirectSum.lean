module

public import Bertrand325.EllipticKummerMT
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum
public import OAI.NumberTheory.Transcendence.Groups.Hodge.MTTannaka
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint

@[expose] public noncomputable section
namespace Bertrand325
open Matrix OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups

/-- Coordinates of the finite direct sum of elliptic homology and the Kummer
structure. The recursion separates the next elliptic factor from the rest. -/
abbrev ellipticKummerSumIndex (κ : Type) : ℕ → Type
  | 0 => Option κ
  | n + 1 => Fin 2 ⊕ ellipticKummerSumIndex κ n

instance ellipticKummerSumIndexFintype {κ : Type} [Fintype κ] :
    (n : ℕ) → Fintype (ellipticKummerSumIndex κ n)
  | 0 => inferInstanceAs (Fintype (Option κ))
  | n + 1 =>
      letI := ellipticKummerSumIndexFintype (κ := κ) n
      inferInstanceAs (Fintype (Fin 2 ⊕ ellipticKummerSumIndex κ n))

instance ellipticKummerSumIndexDecidableEq {κ : Type} [DecidableEq κ] :
    (n : ℕ) → DecidableEq (ellipticKummerSumIndex κ n)
  | 0 => inferInstanceAs (DecidableEq (Option κ))
  | n + 1 =>
      letI := ellipticKummerSumIndexDecidableEq (κ := κ) n
      inferInstanceAs (DecidableEq (Fin 2 ⊕ ellipticKummerSumIndex κ n))

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The direct sum in the category of rational mixed Hodge structures. -/
def ellipticKummerSumMHS : {n : ℕ} → (Fin n → UpperHalfPlane) → (κ → ℂ) →
      MHS (ellipticKummerSumIndex κ n)
  | 0, _, L => kummerComputedMHS L
  | _n + 1, τ, L =>
      (ellipticComputedMHS (τ 0)).sum (ellipticKummerSumMHS (τ ∘ Fin.succ) L)

/-- The block diagonal representation of the direct sum. -/
def ellipticKummerBlockHom : (n : ℕ) →
    ((Fin n → GL (Fin 2) ℂ) × GL (Option κ) ℂ) →* GL (ellipticKummerSumIndex κ n) ℂ
  | 0 => MonoidHom.snd _ _
  | n + 1 =>
      let tail : ((Fin (n + 1) → GL (Fin 2) ℂ) × GL (Option κ) ℂ) →*
          ((Fin n → GL (Fin 2) ℂ) × GL (Option κ) ℂ) := {
        toFun p := (p.1 ∘ Fin.succ, p.2)
        map_one' := rfl
        map_mul' _ _ := rfl }
      glSum.comp (((Pi.evalMonoidHom (fun _ : Fin (n + 1) ↦ GL (Fin 2) ℂ) 0).comp
        (MonoidHom.fst _ _)).prod ((ellipticKummerBlockHom n).comp tail))

private theorem blockHom_succ (n : ℕ)
    (p : (Fin (n + 1) → GL (Fin 2) ℂ) × GL (Option κ) ℂ) :
    ellipticKummerBlockHom (n + 1) p =
      glSum (p.1 0, ellipticKummerBlockHom n (p.1 ∘ Fin.succ, p.2)) := rfl

/-- The block diagonal representation embeds faithful coordinates. -/
theorem ellipticKummerBlockHom_injective : ∀ n,
    Function.Injective (ellipticKummerBlockHom (κ := κ) n)
  | 0 => by
      intro p q h
      exact Prod.ext (funext fun i ↦ Fin.elim0 i) h
  | n + 1 => by
      intro p q h
      rw [blockHom_succ, blockHom_succ] at h
      have he := glSum_injective h
      have ht := ellipticKummerBlockHom_injective n (congrArg Prod.snd he)
      apply Prod.ext
      · funext i
        refine Fin.cases (congrArg Prod.fst he) (fun j ↦ congrFun (congrArg Prod.fst ht) j) i
      · exact congrArg (Prod.snd : (Fin n → GL (Fin 2) ℂ) × GL (Option κ) ℂ → _) ht

/-- The block diagonal representation is regular on invertible matrices. -/
theorem ellipticKummerBlockHom_regular : ∀ n,
    Regular (ellipticKummerBlockHom (κ := κ) n)
  | 0 => regular_snd
  | n + 1 => by
      rw [funext (blockHom_succ (κ := κ) n)]
      have htail : Regular (fun p : (Fin (n + 1) → GL (Fin 2) ℂ) × GL (Option κ) ℂ ↦
          (p.1 ∘ Fin.succ, p.2)) :=
        (regular_pi fun i ↦ regular_fst.apply i.succ).prodMk regular_snd
      exact regular_glSum.comp ((regular_fst.apply 0).prodMk
        ((ellipticKummerBlockHom_regular n).comp htail))

/-- The block diagonal representation commutes with automorphisms of ℂ. -/
theorem ellipticKummerBlockHom_equivariant : ∀ n,
    EquivariantOver ℚ (ellipticKummerBlockHom (κ := κ) n)
  | 0 => fun _ _ _ ↦ rfl
  | n + 1 => by
      intro σ hσ p
      rw [blockHom_succ, blockHom_succ, twist_glSum,
        ellipticKummerBlockHom_equivariant n σ hσ (p.1 ∘ Fin.succ, p.2)]
      rfl

/-- In direct-sum coordinates the simultaneous block action is the actual
Hodge torus action. -/
theorem ellipticKummerSumMHS_action (L : κ → ℂ) (t : HT) :
    ∀ {n : ℕ} (τ : Fin n → UpperHalfPlane),
      (ellipticKummerSumMHS τ L).action t = ellipticKummerBlockHom n
        (fun i ↦ (ellipticComputedMHS (τ i)).action t, (kummerComputedMHS L).action t)
  | 0, _ => rfl
  | n + 1, τ => by
      rw [ellipticKummerSumMHS, MHS.sum_action, blockHom_succ,
        ellipticKummerSumMHS_action L t (τ ∘ Fin.succ)]
      rfl

/-- Identification of the simultaneous block closure with the Mumford–Tate
group of the actual direct sum of mixed Hodge structures. -/
theorem ellipticKummerSumMHS_mt {n : ℕ} (τ : Fin n → UpperHalfPlane) (L : κ → ℂ) :
    (ellipticKummerMTGroup τ L).map (ellipticKummerBlockHom n) =
      (ellipticKummerSumMHS τ L).mt := by
  unfold ellipticKummerMTGroup MHS.mt
  rw [(ellipticKummerBlockHom_regular n).map_zSubgroupClosureOver
    (ellipticKummerBlockHom_equivariant n), ← Set.range_comp']
  congr 1
  congr 1
  funext t
  exact (ellipticKummerSumMHS_action L t τ).symm

/-- The direct sum's Mumford–Tate group is also the image of the tensor
automorphism group of its generated rational Hodge category. -/
theorem ellipticKummerSumMHS_tannaka {n : ℕ} (τ : Fin n → UpperHalfPlane) (L : κ → ℂ) :
    Set.range ((ellipticKummerSumMHS τ L).mtEval ℂ) =
      (ellipticKummerMTGroup τ L).map (ellipticKummerBlockHom n) := by
  rw [MHS.MTAut.range_eval_complex, ellipticKummerSumMHS_mt]

/-- Dimension of the actual Tannakian group in the faithful direct-sum
representation. -/
theorem ellipticKummerSumMHS_mt_zdim {n : ℕ} (τ : Fin (n + 1) → UpperHalfPlane) (L : κ → ℂ)
    (ht : ∀ i, Transcendental ℚ (τ i : ℂ))
    (hno : ∀ i j, i ≠ j → ∀ a b c d : ℚ, c ≠ 0 ∨ d ≠ 0 →
      (a : ℂ) * (τ i : ℂ) + b ≠ ((c : ℂ) * (τ i : ℂ) + d) * (τ j : ℂ))
    (hL : LinearIndependent ℚ (Option.elim' theta L)) :
    zdim ((ellipticKummerSumMHS τ L).mt : Set (GL (ellipticKummerSumIndex κ (n + 1)) ℂ)) =
      1 + Fintype.card κ + 3 * (n + 1) := by
  rw [← ellipticKummerSumMHS_mt, Subgroup.coe_map,
    (ellipticKummerBlockHom_regular (n + 1)).zdim_image_of_injective
      (ellipticKummerBlockHom_injective (n + 1)), ellipticKummerMTGroup_zdim τ L 0 ht hno hL,
    Fintype.card_fin]

private def emptyLog : Empty → ℂ := Empty.elim

private def tateBlock : ℂˣ →* GL (Option Empty) ℂ where
  toFun d := kummerAffine d emptyLog
  map_one' := by
    apply Units.ext
    rw [kummerAffine_matrix]
    ext (i | i) (j | j)
    · simp
    · exact j.elim
    · exact i.elim
    · exact i.elim
  map_mul' d e := by
    change kummerAffine (d * e) emptyLog = kummerAffine d emptyLog * kummerAffine e emptyLog
    rw [kummerAffine_mul]
    congr 1
    funext i
    exact i.elim

set_option maxHeartbeats 2000000 in
private theorem tateBlock_regular : Regular tateBlock := by
  have h : Regular (fun d : ℂˣ ↦ (d, emptyLog)) := regular_id.prodMk regular_const
  change Regular (fun d : ℂˣ ↦ kummerAffine d emptyLog)
  exact (kummerAffine_regular (ι := Empty)).comp (f := fun d : ℂˣ ↦ (d, emptyLog)) h

private theorem tateBlock_twist (σ : GalC) (d : ℂˣ) :
    twist σ (tateBlock d) = tateBlock (twist σ d) := by
  apply Units.ext
  change (twist σ (kummerAffine d emptyLog)).val = (kummerAffine (twist σ d) emptyLog).val
  rw [show (twist σ (kummerAffine d emptyLog)).val = twist σ (kummerAffine d emptyLog).val from
    twist_gl_val σ (kummerAffine d emptyLog), kummerAffine_matrix, kummerAffine_matrix]
  ext (i | i) (j | j)
  · rfl
  · exact j.elim
  · exact i.elim
  · exact i.elim

private theorem tateBlock_action (L : κ → ℂ) (t : HT) :
    (kummerComputedMHS emptyLog).action t = tateBlock ((kummerComputedMHS L).action t).det := by
  apply Units.ext
  change ((kummerComputedMHS emptyLog).action t).val =
    (kummerAffine ((kummerComputedMHS L).action t).det emptyLog).val
  rw [kummerComputedMHS_action_matrix, kummerAffine_matrix]
  ext (i | i) (j | j)
  · change hodgeChar (-1, -1) t = ((kummerComputedMHS L).action t).val.det
    rw [kummerComputedMHS_action_det]
    simp [hodgeChar_apply]
  · exact j.elim
  · exact i.elim
  · exact i.elim

/-- The direct sum with the extra Tate structure used in the comparison
graph. The empty Kummer construction is the rank-one Tate structure. -/
def ellipticKummerTateMHS {n : ℕ} (τ : Fin n → UpperHalfPlane) (L : κ → ℂ) :
    MHS (ellipticKummerSumIndex κ n ⊕ Option Empty) :=
  (ellipticKummerSumMHS τ L).sum (kummerComputedMHS (fun i : Empty ↦ i.elim))

private def ellipticKummerTateHom (n : ℕ) :
    ((Fin n → GL (Fin 2) ℂ) × GL (Option κ) ℂ) →*
      GL (ellipticKummerSumIndex κ n ⊕ Option Empty) ℂ :=
  glSum.comp ((ellipticKummerBlockHom n).prod
    (tateBlock.comp (GeneralLinearGroup.det.comp (MonoidHom.snd _ _))))

private theorem ellipticKummerTateHom_regular (n : ℕ) :
    Regular (ellipticKummerTateHom (κ := κ) n) :=
  regular_glSum.comp ((ellipticKummerBlockHom_regular n).prodMk
    (tateBlock_regular.comp regular_snd.gl_det))

private theorem ellipticKummerTateHom_injective (n : ℕ) :
    Function.Injective (ellipticKummerTateHom (κ := κ) n) := by
  intro p q h
  exact ellipticKummerBlockHom_injective n (congrArg Prod.fst (glSum_injective h))

private theorem ellipticKummerTateHom_equivariant (n : ℕ) :
    EquivariantOver ℚ (ellipticKummerTateHom (κ := κ) n) := by
  intro σ hσ p
  have hdet : twist σ p.2.det = (twist σ p.2).det := by
    apply Units.ext
    change twist σ p.2.val.det = (twist σ p.2).val.det
    rw [show (twist σ p.2).val = twist σ p.2.val from twist_gl_val σ p.2, twist_matrix_det]
  change twist σ (glSum (ellipticKummerBlockHom n p, tateBlock p.2.det)) =
    glSum (ellipticKummerBlockHom n (twist σ p), tateBlock (twist σ p.2).det)
  rw [twist_glSum, ellipticKummerBlockHom_equivariant n σ hσ p, tateBlock_twist, hdet]

private theorem ellipticKummerTateMHS_action {n : ℕ}
    (τ : Fin n → UpperHalfPlane) (L : κ → ℂ) (t : HT) :
    (ellipticKummerTateMHS τ L).action t = ellipticKummerTateHom n
      (fun i ↦ (ellipticComputedMHS (τ i)).action t, (kummerComputedMHS L).action t) := by
  unfold ellipticKummerTateMHS
  rw [MHS.sum_action, ellipticKummerSumMHS_action]
  change glSum (_, (kummerComputedMHS emptyLog).action t) = _
  rw [tateBlock_action L]
  rfl

private theorem ellipticKummerTateMHS_mt {n : ℕ} (τ : Fin n → UpperHalfPlane) (L : κ → ℂ) :
    (ellipticKummerMTGroup τ L).map (ellipticKummerTateHom n) =
      (ellipticKummerTateMHS τ L).mt := by
  unfold ellipticKummerMTGroup MHS.mt
  rw [(ellipticKummerTateHom_regular n).map_zSubgroupClosureOver
    (ellipticKummerTateHom_equivariant n), ← Set.range_comp']
  congr 1
  congr 1
  funext t
  exact (ellipticKummerTateMHS_action τ L t).symm

/-- The dimension for the comparison system with the separate Tate summand
is unchanged because its action is already the Kummer determinant. -/
theorem ellipticKummerTateMHS_mt_zdim {n : ℕ} (τ : Fin (n + 1) → UpperHalfPlane) (L : κ → ℂ)
    (ht : ∀ i, Transcendental ℚ (τ i : ℂ))
    (hno : ∀ i j, i ≠ j → ∀ a b c d : ℚ, c ≠ 0 ∨ d ≠ 0 →
      (a : ℂ) * (τ i : ℂ) + b ≠ ((c : ℂ) * (τ i : ℂ) + d) * (τ j : ℂ))
    (hL : LinearIndependent ℚ (Option.elim' theta L)) :
    zdim ((ellipticKummerTateMHS τ L).mt :
      Set (GL (ellipticKummerSumIndex κ (n + 1) ⊕ Option Empty) ℂ)) =
      1 + Fintype.card κ + 3 * (n + 1) := by
  rw [← ellipticKummerTateMHS_mt, Subgroup.coe_map,
    (ellipticKummerTateHom_regular (n + 1)).zdim_image_of_injective
      (ellipticKummerTateHom_injective (n + 1)), ellipticKummerMTGroup_zdim τ L 0 ht hno hL,
    Fintype.card_fin]

end Bertrand325
