module

public import Bertrand325.EllipticSurjectivity
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace Bertrand325

/-- The nonsingular affine points of the lattice cubic, with their topology
as a subspace of the complex affine plane. -/
abbrev NomeAffineLocus (τ : UpperHalfPlane) :=
  {p : ℂ × ℂ // (periodCubic (nomePeriodPair τ)).toAffine.Nonsingular p.1 p.2}

/-- Nonsingularity agrees with the closed cubic equation for this curve. -/
theorem isClosed_nomeAffineLocus (τ : UpperHalfPlane) :
    IsClosed {p : ℂ × ℂ | (periodCubic (nomePeriodPair τ)).toAffine.Nonsingular p.1 p.2} := by
  let W := (periodCubic (nomePeriodPair τ)).toAffine
  change IsClosed {p : ℂ × ℂ | W.Nonsingular p.1 p.2}
  simp only [← WeierstrassCurve.Affine.equation_iff_nonsingular (W := W),
    WeierstrassCurve.Affine.equation_iff]
  exact isClosed_eq (by fun_prop) (by fun_prop)

private theorem eventually_norm_weierstrassP_gt_at_pole (L : PeriodPair) {z : ℂ}
    (hz : z ∈ L.lattice) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ w in 𝓝 z, w ∉ L.lattice → R < ‖L.weierstrassP w‖ := by
  have close (a : ℂ) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ w in 𝓝 z, ‖weierstrassInverseDifference L a w‖ < ε := by
    have hA := (weierstrassInverseDifference_analytic_pole L a hz).continuousAt
    have hval : weierstrassInverseDifference L a z = 0 := by
      simp [weierstrassInverseDifference, hz]
    have h := hA.eventually (Metric.ball_mem_nhds _ hε)
    simpa only [Metric.mem_ball, hval, dist_zero_right] using h
  filter_upwards [close 0 (inv_pos.mpr hR), close 1 zero_lt_one] with w hw hw₁ hp
  have hp₀ : L.weierstrassP w ≠ 0 := by
    intro he
    simp [weierstrassInverseDifference, hp, he] at hw₁
  simp only [weierstrassInverseDifference, hp, ite_false, sub_zero, norm_inv] at hw
  exact (inv_lt_inv₀ (norm_pos_iff.mpr hp₀) hR).mp hw

/-- The actual torus point map, with the point at infinity giving the
one-point compactification of the nonsingular affine locus. -/
def nomeTorusOnePointEquiv (τ : UpperHalfPlane) :
    PeriodTorus (nomePeriodPair τ) ≃ OnePoint (NomeAffineLocus τ) :=
  (nomeTorusPointEquiv τ).trans (periodCubic (nomePeriodPair τ)).toAffine.nonsingularPointEquiv

/-- The compactified point map is continuous at all finite points and poles. -/
theorem continuous_nomeTorusOnePointEquiv (τ : UpperHalfPlane) :
    Continuous (nomeTorusOnePointEquiv τ) := by
  classical
  let L := nomePeriodPair τ
  let e : (periodCubic L).toAffine.Point ≃ OnePoint (NomeAffineLocus τ) :=
    (periodCubic L).toAffine.nonsingularPointEquiv
  have hquot := QuotientAddGroup.isQuotientMap_mk L.lattice.toAddSubgroup
  refine hquot.continuous_iff.mpr (continuous_iff_continuousAt.mpr fun z => ?_)
  change ContinuousAt (fun w => (e (nomeEllipticPoint τ w) : OnePoint (NomeAffineLocus τ))) z
  by_cases hz : z ∈ L.lattice
  · have he : (e (nomeEllipticPoint τ z) : OnePoint (NomeAffineLocus τ)) = OnePoint.infty := by
      rw [(nomeEllipticPoint_eq_zero_iff τ z).mpr hz]
      rfl
    change Filter.map (fun w => (e (nomeEllipticPoint τ w) : OnePoint (NomeAffineLocus τ)))
      (𝓝 z) ≤ 𝓝 (e (nomeEllipticPoint τ z) : OnePoint (NomeAffineLocus τ))
    rw [he, OnePoint.le_nhds_infty]
    intro K _ hK
    have hfst : Continuous (fun p : NomeAffineLocus τ => (p : ℂ × ℂ).1) :=
      continuous_fst.comp continuous_subtype_val
    obtain ⟨B, hBpos, hB⟩ := (hK.image hfst).isBounded.exists_pos_norm_le
    change ∀ᶠ w in 𝓝 z, (e (nomeEllipticPoint τ w) : OnePoint (NomeAffineLocus τ)) ∈ _
    filter_upwards [eventually_norm_weierstrassP_gt_at_pole L hz hBpos] with w hw
    by_cases hwL : w ∈ L.lattice
    · rw [(nomeEllipticPoint_eq_zero_iff τ w).mpr hwL]
      exact Or.inr rfl
    · have hwL' : w ∉ (nomePeriodPair τ).lattice := hwL
      let a : NomeAffineLocus τ :=
        ⟨⟨L.weierstrassP w, L.derivWeierstrassP w / 2⟩, weierstrass_point_nonsingular τ w hwL'⟩
      have ha : a ∉ K := fun h => (not_lt_of_ge (hB _ ⟨a, h, rfl⟩)) (hw hwL)
      refine Or.inl ⟨a, ha, ?_⟩
      simp [e, nomeEllipticPoint, hwL', a, L]
      rfl
  · have hU : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    let F : ℂ → ℂ × ℂ := fun w => (L.weierstrassP w, L.derivWeierstrassP w / 2)
    have hF : ContinuousAt F z :=
      (L.analyticOnNhd_weierstrassP z hz).continuousAt.prodMk
        ((L.analyticOnNhd_derivWeierstrassP z hz).continuousAt.div_const 2)
    let G : ℂ → NomeAffineLocus τ := fun w =>
      if hw : w ∉ (nomePeriodPair τ).lattice then ⟨F w, weierstrass_point_nonsingular τ w hw⟩
      else ⟨F z, weierstrass_point_nonsingular τ z hz⟩
    have hG : ContinuousAt G z := by
      have hsub : Topology.IsInducing (Subtype.val : NomeAffineLocus τ → ℂ × ℂ) := ⟨rfl⟩
      refine hsub.continuousAt_iff.mpr (hF.congr_of_eventuallyEq ?_)
      filter_upwards [hU] with w hw
      have hw' : w ∉ (nomePeriodPair τ).lattice := hw
      simp [G, hw']
    refine (OnePoint.continuous_coe.continuousAt.comp hG).congr_of_eventuallyEq ?_
    filter_upwards [hU] with w hw
    have hw' : w ∉ (nomePeriodPair τ).lattice := hw
    simp [G, e, F, L, nomeEllipticPoint, hw']
    rfl

set_option maxHeartbeats 400000 in
/-- The actual period torus is homeomorphic to the compactified nonsingular
affine cubic. In this topology, the pole coset is the point at infinity. -/
def nomeTorusHomeomorph (τ : UpperHalfPlane) :
    PeriodTorus (nomePeriodPair τ) ≃ₜ OnePoint (NomeAffineLocus τ) := by
  let L := nomePeriodPair τ
  let f : ℂ → PeriodTorus L := QuotientAddGroup.mk
  have hp : ∀ z w, w ∈ L.lattice → f (z + w) = f z := by
    intro z w hw
    change QuotientAddGroup.mk (z + w) = QuotientAddGroup.mk z
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff w).mpr hw, add_zero]
  have hc := IsZLattice.isCompact_range_of_periodic L.lattice f (periodTorusCover L).continuous hp
  have hsurj : Function.Surjective f := QuotientAddGroup.mk_surjective
  letI : CompactSpace (PeriodTorus L) := ⟨by simpa only [hsurj.range_eq] using hc⟩
  letI : LocallyCompactSpace (NomeAffineLocus τ) := (isClosed_nomeAffineLocus τ).locallyCompactSpace
  exact (nomeTorusOnePointEquiv τ).toHomeomorphOfContinuousClosed
    (continuous_nomeTorusOnePointEquiv τ) (continuous_nomeTorusOnePointEquiv τ).isClosedMap

@[simp] theorem nomeTorusHomeomorph_zero (τ : UpperHalfPlane) :
    nomeTorusHomeomorph τ 0 = OnePoint.infty := by
  change (nomeTorusOnePointEquiv τ) (QuotientAddGroup.mk 0) = OnePoint.infty
  change (periodCubic (nomePeriodPair τ)).toAffine.nonsingularPointEquiv
    (nomeEllipticPoint τ 0) = OnePoint.infty
  rw [(nomeEllipticPoint_eq_zero_iff τ 0).mpr (zero_mem _)]
  rfl

end Bertrand325
