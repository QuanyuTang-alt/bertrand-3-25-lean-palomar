module

public import Bertrand325.EllipticPeriodComparison
public import Bertrand325.OpposedFiltrations
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open Matrix OAI.NumberTheory.Transcendence.Groups

/-- The homology Hodge line is the kernel of integration of the genuine
invariant differential with its actual periods 1 and τ. -/
def ellipticPeriodRow (τ : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := v 0+τ*v 1
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' c v := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def ellipticHomologyWeight (w : ℤ) : Submodule ℂ (Fin 2 → ℂ) :=
  if w < -1 then ⊥ else ⊤

def ellipticHomologyHodge (τ : ℂ) (p : ℤ) : Submodule ℂ (Fin 2 → ℂ) :=
  if p < 0 then ⊤ else if p=0 then (ellipticPeriodRow τ).ker else ⊥

/-- Upper-half-plane positivity proves the two actual period rows are distinct. -/
theorem elliptic_period_conj_ne (τ : UpperHalfPlane) : (τ:ℂ)-star (τ:ℂ)≠0 := by
  intro h
  have hi := congrArg Complex.im h
  change (τ:ℂ).im-(-(τ:ℂ).im)=0 at hi
  have ht := τ.im_pos
  change 0<(τ:ℂ).im at ht
  linarith

/-- The actual invariant differential and its conjugate have disjoint kernels. -/
theorem ellipticPeriodRows_disjoint (τ : UpperHalfPlane) :
    Disjoint (ellipticPeriodRow (τ:ℂ)).ker (ellipticPeriodRow (star (τ:ℂ))).ker := by
  rw [Submodule.disjoint_def]
  intro v hf hg
  change v 0+(τ:ℂ)*v 1=0 at hf
  change v 0+star (τ:ℂ)*v 1=0 at hg
  have hv : v 1=0 := by
    apply (mul_eq_zero.mp (show ((τ:ℂ)-star (τ:ℂ))*v 1=0 by linear_combination hf-hg)).resolve_left
    exact elliptic_period_conj_ne τ
  have h0 : v 0=0 := by simpa only [hv,mul_zero,add_zero] using hf
  funext i
  fin_cases i <;> assumption

/-- Every actual Betti vector decomposes into the invariant differential's
Hodge line and its conjugate, with explicit coefficients from the true periods. -/
theorem ellipticPeriodRows_sup (τ : UpperHalfPlane) :
    (ellipticPeriodRow (τ:ℂ)).ker ⊔ (ellipticPeriodRow (star (τ:ℂ))).ker=⊤ := by
  apply top_unique
  intro v _
  let d := (τ:ℂ)-star (τ:ℂ)
  let a := -(v 0+star (τ:ℂ)*v 1)/d
  let b := (v 0+(τ:ℂ)*v 1)/d
  apply Submodule.mem_sup.mpr
  refine ⟨![-(τ:ℂ)*a,a],?_,![-star (τ:ℂ)*b,b],?_,?_⟩
  · change -(τ:ℂ)*a+(τ:ℂ)*a=0
    ring
  · change -star (τ:ℂ)*b+star (τ:ℂ)*b=0
    ring
  · funext i
    fin_cases i
    · change -(τ:ℂ)*a+(-star (τ:ℂ)*b)=v 0
      dsimp [a,b,d]
      change -(τ:ℂ)*(-(v 0+star (τ:ℂ)*v 1)/((τ:ℂ)-star (τ:ℂ)))+
        (-star (τ:ℂ))*((v 0+(τ:ℂ)*v 1)/((τ:ℂ)-star (τ:ℂ)))=v 0
      rw [← mul_div_assoc,← mul_div_assoc,← add_div]
      apply (div_eq_iff (elliptic_period_conj_ne τ)).mpr
      ring
    · change a+b=v 1
      dsimp [a,b,d]
      change -(v 0+star (τ:ℂ)*v 1)/((τ:ℂ)-star (τ:ℂ))+
        (v 0+(τ:ℂ)*v 1)/((τ:ℂ)-star (τ:ℂ))=v 1
      rw [← add_div]
      apply (div_eq_iff (elliptic_period_conj_ne τ)).mpr
      ring

theorem ellipticHomologyWeight_mono : Monotone ellipticHomologyWeight := by
  intro a b hab
  unfold ellipticHomologyWeight
  split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega

theorem ellipticHomologyHodge_anti (τ : ℂ) : Antitone (ellipticHomologyHodge τ) := by
  intro a b hab
  unfold ellipticHomologyHodge
  split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega

/-- Full opposition is proved from the actual two periods; no Hodge
realizability or opposition premise is supplied. -/
theorem elliptic_actual_filtrations_opposed (τ : UpperHalfPlane) :
    IsOpposedFiltration ellipticHomologyWeight (ellipticHomologyHodge (τ:ℂ))
      (ellipticHomologyHodge (star (τ:ℂ))) := by
  apply opposedFiltration_of_short ellipticHomologyWeight_mono
    (by simp [ellipticHomologyWeight]) (by simp [ellipticHomologyWeight])
    (ellipticHomologyHodge_anti _) (by simp [ellipticHomologyHodge])
    (by simp [ellipticHomologyHodge]) (ellipticHomologyHodge_anti _)
    (by simp [ellipticHomologyHodge]) (by simp [ellipticHomologyHodge])
  · simp [ellipticHomologyWeight]
  · simp [ellipticHomologyWeight]
  · simp [ellipticHomologyWeight]
  · simp [ellipticHomologyWeight]
  · simpa [ellipticHomologyWeight,ellipticHomologyHodge] using
      (ellipticPeriodRows_disjoint τ).eq_bot.le
  · simpa [ellipticHomologyWeight,ellipticHomologyHodge] using
      (ellipticPeriodRows_sup τ).ge

/-- The second filtration is the genuine conjugation of the first. -/
theorem ellipticHomologyHodge_conj (τ : ℂ) (p : ℤ) :
    ellipticHomologyHodge (star τ) p=conjSub (ellipticHomologyHodge τ p) := by
  ext v
  rw [mem_conjSub]
  unfold ellipticHomologyHodge
  split_ifs
  · trivial
  · simp only [LinearMap.mem_ker,ellipticPeriodRow]
    change (v 0+star τ*v 1=0) ↔ (star (v 0)+τ*star (v 1)=0)
    rw [← star_eq_zero]
    simp only [star_add,star_mul,star_star,mul_comm]
  · simp only [Submodule.mem_bot,star_eq_zero]

/-- The actual pure weight -1 rational Hodge structure in period coordinates.
The geometric three-realization identification is not asserted by this definition. -/
def ellipticComputedMHS (τ : UpperHalfPlane) : MHS (Fin 2) where
  W := ellipticHomologyWeight
  F := ellipticHomologyHodge (τ:ℂ)
  defined_W w := by
    unfold ellipticHomologyWeight
    split_ifs
    · intro σ hσ v hv
      have h : v=0 := hv
      subst v
      change (fun i : Fin 2 ↦ σ 0) = 0
      funext i
      exact map_zero σ
    · intro σ hσ v hv
      trivial
  opposed := by
    have h := elliptic_actual_filtrations_opposed τ
    have hc : ellipticHomologyHodge (star (τ:ℂ)) =
        fun p ↦ conjSub (ellipticHomologyHodge (τ:ℂ) p) := funext (ellipticHomologyHodge_conj _)
    rw [hc] at h
    exact {
      monoW := h.monoW
      antiF := h.antiF
      antiG := h.antiG
      botW := h.botW
      topW := h.topW
      botF := h.botF
      topF := h.topF
      botG := h.botG
      topG := h.topG
      disjoint := h.disjoint
      spanning := h.spanning }

theorem ellipticComputedMHS_F_zero (τ : UpperHalfPlane) (v : Fin 2 → ℂ) :
    v ∈ (ellipticComputedMHS τ).F 0 ↔ v 0+(τ:ℂ)*v 1=0 := by
  simp [ellipticComputedMHS,ellipticHomologyHodge,ellipticPeriodRow]

/-- The actual Deligne Hodge piece (-1,0) is the conjugate period-row kernel. -/
theorem ellipticComputedMHS_piece_left (τ : UpperHalfPlane) :
    (ellipticComputedMHS τ).piece (-1,0)=(ellipticPeriodRow (star (τ:ℂ))).ker := by
  change delignePiece ellipticHomologyWeight (ellipticHomologyHodge (τ:ℂ))
    (fun q ↦ conjSub (ellipticHomologyHodge (τ:ℂ) q)) (-1,0)=_
  have hc : (fun q ↦ conjSub (ellipticHomologyHodge (τ:ℂ) q)) =
      ellipticHomologyHodge (star (τ:ℂ)) := (funext (ellipticHomologyHodge_conj _)).symm
  rw [hc]
  unfold delignePiece
  have ht : deligneTail ellipticHomologyWeight (ellipticHomologyHodge (star (τ:ℂ))) (-1) (-1)=⊥ := by
    apply bot_unique
    apply iSup₂_le
    intro j hj
    by_cases h : j < -1
    · simp [ellipticHomologyWeight,h]
    · have he : j = -1 := by omega
      subst j
      simp [ellipticHomologyHodge]
  change ellipticHomologyWeight (-1) ⊓ ellipticHomologyHodge (τ:ℂ) (-1) ⊓
    (ellipticHomologyWeight (-1) ⊓ ellipticHomologyHodge (star (τ:ℂ)) 0 ⊔
      deligneTail ellipticHomologyWeight (ellipticHomologyHodge (star (τ:ℂ))) (-1) (-1)) = _
  rw [ht]
  simp [ellipticHomologyWeight,ellipticHomologyHodge]

/-- The actual Deligne Hodge piece (0,-1) is the true period-row kernel. -/
theorem ellipticComputedMHS_piece_right (τ : UpperHalfPlane) :
    (ellipticComputedMHS τ).piece (0,-1)=(ellipticPeriodRow (τ:ℂ)).ker := by
  change delignePiece ellipticHomologyWeight (ellipticHomologyHodge (τ:ℂ))
    (fun q ↦ conjSub (ellipticHomologyHodge (τ:ℂ) q)) (0,-1)=_
  have hc : (fun q ↦ conjSub (ellipticHomologyHodge (τ:ℂ) q)) =
      ellipticHomologyHodge (star (τ:ℂ)) := (funext (ellipticHomologyHodge_conj _)).symm
  rw [hc]
  unfold delignePiece
  simp [ellipticHomologyWeight,ellipticHomologyHodge]

/-- The Hodge action on the actual homology Hodge line. -/
theorem ellipticComputedMHS_action_right (τ : UpperHalfPlane) (t : HT)
    (v : Fin 2 → ℂ) (hv : v ∈ (ellipticPeriodRow (τ:ℂ)).ker) :
    ((ellipticComputedMHS τ).action t).val *ᵥ v = (t.2:ℂ)⁻¹ • v := by
  have h := (ellipticComputedMHS τ).action_mulVec t
    (show v ∈ (ellipticComputedMHS τ).piece (0,-1) from (ellipticComputedMHS_piece_right τ) ▸ hv)
  simpa [hodgeChar_apply] using h

/-- The Hodge action on the conjugate of the actual homology Hodge line. -/
theorem ellipticComputedMHS_action_left (τ : UpperHalfPlane) (t : HT)
    (v : Fin 2 → ℂ) (hv : v ∈ (ellipticPeriodRow (star (τ:ℂ))).ker) :
    ((ellipticComputedMHS τ).action t).val *ᵥ v = (t.1:ℂ)⁻¹ • v := by
  have h := (ellipticComputedMHS τ).action_mulVec t
    (show v ∈ (ellipticComputedMHS τ).piece (-1,0) from (ellipticComputedMHS_piece_left τ) ▸ hv)
  simpa [hodgeChar_apply] using h

/-- Exact source eigenvectors, calculated from the two real periods. -/
theorem ellipticComputedMHS_eigenvectors (τ : UpperHalfPlane) (t : HT) :
    ((ellipticComputedMHS τ).action t).val *ᵥ ![-(τ:ℂ),1]=(t.2:ℂ)⁻¹ • ![-(τ:ℂ),1] ∧
    ((ellipticComputedMHS τ).action t).val *ᵥ ![-star (τ:ℂ),1]=(t.1:ℂ)⁻¹ • ![-star (τ:ℂ),1] := by
  constructor
  · apply ellipticComputedMHS_action_right
    change -(τ:ℂ)+(τ:ℂ)*1=0
    ring
  · apply ellipticComputedMHS_action_left
    change -star (τ:ℂ)+star (τ:ℂ)*1=0
    ring

end Bertrand325
