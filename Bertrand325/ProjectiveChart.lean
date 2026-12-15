module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Set Filter Topology
open scoped LinearAlgebra.Projectivization

namespace Bertrand325.ProjectiveChart

abbrev V := Fin 3 → ℂ
abbrev CP2 := ℙ ℂ V
abbrev NV := {v : V // v ≠ 0}

private theorem ne_zero_of_coord {v : V} {i : Fin 3} (hi : v i ≠ 0) : v ≠ 0 :=
  fun h => hi (congrFun h i)

private theorem exists_ne_zero_coord {v : V} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra! h
  exact hv (funext h)

private theorem eq_iff_minors (v w : NV) :
    Projectivization.mk' ℂ v = Projectivization.mk' ℂ w ↔
      ∀ i j : Fin 3, v.val i * w.val j = w.val i * v.val j := by
  change Projectivization.mk ℂ v.val v.property = Projectivization.mk ℂ w.val w.property ↔ _
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩ i j
    rw [← ha]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    obtain ⟨j, hj⟩ := exists_ne_zero_coord w.property
    refine ⟨v.val j / w.val j, ?_⟩
    funext i
    change v.val j / w.val j * w.val i = v.val i
    rw [div_mul_eq_mul_div]
    exact (div_eq_iff hj).2 ((mul_comm _ _).trans (h i j).symm)

theorem plane_t2 : T2Space CP2 := by
  apply (t2Space_iff_of_isOpenQuotientMap
    (Projectivization.isOpenQuotientMap_mk' (K := ℂ) (V := V))).mpr
  have he : {p : NV × NV | Projectivization.mk' ℂ p.1 = Projectivization.mk' ℂ p.2} =
      ⋂ i : Fin 3, ⋂ j : Fin 3,
        {p : NV × NV | p.1.val i * p.2.val j = p.2.val i * p.1.val j} := by
    ext p
    simpa only [mem_ofPred_eq, mem_iInter] using eq_iff_minors p.1 p.2
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have hl (k : Fin 3) : Continuous (fun p : NV × NV => p.1.val k) :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
  have hr (k : Fin 3) : Continuous (fun p : NV × NV => p.2.val k) :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
  exact isClosed_eq ((hl i).mul (hr j)) ((hr i).mul (hl j))

theorem plane_compact : CompactSpace CP2 := by
  let S := Metric.sphere (0 : V) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hn (u : S) : ‖(u : V)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using (show (u : V) ∈ Metric.sphere (0 : V) 1 from u.property)
  have hu (u : S) : (u : V) ≠ 0 := by
    intro h
    simpa [h] using hn u
  let q (u : S) : CP2 := Projectivization.mk ℂ (u : V) (hu u)
  have hq : Continuous q := Projectivization.continuous_mk continuous_subtype_val hu
  apply Function.Surjective.compactSpace hq
  intro p
  have hp : ‖p.rep‖ ≠ 0 := norm_ne_zero_iff.mpr p.rep_ne_zero
  let v : V := ((‖p.rep‖ : ℂ)⁻¹) • p.rep
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖(‖p.rep‖ : ℂ)⁻¹‖ * ‖p.rep‖ by exact norm_smul _ _,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hp]
  let u : S := ⟨v, by
    change v ∈ Metric.sphere (0 : V) 1
    simpa only [Metric.mem_sphere, dist_zero_right] using hv⟩
  refine ⟨u, ?_⟩
  change Projectivization.mk ℂ v (hu u) = p
  conv_rhs => rw [← Projectivization.mk_rep p]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(‖p.rep‖ : ℂ)⁻¹, rfl⟩

def zOpen : Set CP2 := {p | p.rep 2 ≠ 0}

@[simp] theorem mem_zOpen_mk (v : V) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ zOpen ↔ v 2 ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change (Projectivization.mk ℂ v hv).rep 2 ≠ 0 ↔ v 2 ≠ 0
  rw [← ha]
  simp [Units.smul_def, Pi.smul_apply, smul_eq_mul, a.ne_zero]

theorem isOpen_zOpen : IsOpen zOpen := by
  rw [← (Projectivization.isQuotientMap_mk' (K := ℂ) (V := V)).isOpen_preimage]
  have he : Projectivization.mk' ℂ ⁻¹' zOpen = {v : NV | v.val 2 ≠ 0} := by
    ext v
    exact mem_zOpen_mk v.val v.property
  rw [he]
  exact isOpen_ne_fun ((continuous_apply 2).comp continuous_subtype_val) continuous_const

/-- The usual coordinate ratio. Division by zero is set to zero, and continuity
will only be used on the chart with nonzero denominator. -/
def coordRatio (i : Fin 3) : CP2 → ℂ :=
  Projectivization.lift (fun v => v.val i / v.val 2) (by
    intro v w t ht
    have htn : t ≠ 0 := fun h => v.property (by simpa only [h, zero_smul] using ht)
    rw [ht]
    simpa only [Pi.smul_apply, smul_eq_mul] using mul_div_mul_left (w.val i) (w.val 2) htn)

@[simp] theorem coordRatio_mk (i : Fin 3) (v : V) (hv : v ≠ 0) :
    coordRatio i (Projectivization.mk ℂ v hv) = v i / v 2 := rfl

theorem continuous_coordRatio_onZ (i : Fin 3) :
    Continuous (fun p : zOpen => coordRatio i p.val) := by
  let q : NV → CP2 := Projectivization.mk' ℂ
  have hq : IsOpenQuotientMap q := Projectivization.isOpenQuotientMap_mk'
  apply (hq.restrictPreimage zOpen).isQuotientMap.continuous_iff.mpr
  let v (a : q ⁻¹' zOpen) := a.val.val
  have hc (k : Fin 3) : Continuous (fun a : q ⁻¹' zOpen => v a k) :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hz (a : q ⁻¹' zOpen) : v a 2 ≠ 0 := (mem_zOpen_mk a.val.val a.val.property).1 a.property
  change Continuous (fun a : q ⁻¹' zOpen => v a i / v a 2)
  exact (hc i).div (hc 2) hz

def vecAff (p : ℂ × ℂ) : V := ![p.1, p.2, 1]

theorem vecAff_nonzero (p : ℂ × ℂ) : vecAff p ≠ 0 :=
  @ne_zero_of_coord (vecAff p) 2 one_ne_zero

def affPlane (p : ℂ × ℂ) : CP2 := Projectivization.mk ℂ (vecAff p) (vecAff_nonzero p)

theorem continuous_affPlane : Continuous affPlane := by
  apply Projectivization.continuous_mk _ vecAff_nonzero
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_const

@[simp] theorem affPlane_mem_zOpen (p : ℂ × ℂ) : affPlane p ∈ zOpen :=
  (mem_zOpen_mk (vecAff p) (vecAff_nonzero p)).2 one_ne_zero

theorem affPlane_ratio (p : zOpen) :
    affPlane (coordRatio 0 p.val, coordRatio 1 p.val) = p.val := by
  let v := p.val.rep
  have hv := p.val.rep_ne_zero
  have hz : v 2 ≠ 0 := p.property
  have hr (i : Fin 3) : coordRatio i p.val = v i / v 2 := by
    conv_lhs => rw [← Projectivization.mk_rep p.val]
    rfl
  rw [hr, hr]
  conv_rhs => rw [← Projectivization.mk_rep p.val]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨(v 2)⁻¹, ?_⟩
  funext i
  fin_cases i
  · change (v 2)⁻¹ * v 0 = v 0 / v 2
    rw [div_eq_mul_inv, mul_comm]
  · change (v 2)⁻¹ * v 1 = v 1 / v 2
    rw [div_eq_mul_inv, mul_comm]
  · change (v 2)⁻¹ * v 2 = 1
    exact inv_mul_cancel₀ hz

def affPlaneHomeomorph : (ℂ × ℂ) ≃ₜ zOpen where
  toFun p := ⟨affPlane p, affPlane_mem_zOpen p⟩
  invFun p := (coordRatio 0 p.val, coordRatio 1 p.val)
  left_inv p := by
    change (p.1 / (1 : ℂ), p.2 / (1 : ℂ)) = p
    simp
  right_inv p := Subtype.ext (affPlane_ratio p)
  continuous_toFun := continuous_affPlane.subtype_mk affPlane_mem_zOpen
  continuous_invFun := (continuous_coordRatio_onZ 0).prodMk (continuous_coordRatio_onZ 1)

theorem isEmbedding_affPlane : IsEmbedding affPlane :=
  IsEmbedding.subtypeVal.comp affPlaneHomeomorph.isEmbedding

end Bertrand325.ProjectiveChart
