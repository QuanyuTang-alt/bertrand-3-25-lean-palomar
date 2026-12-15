module

public import Bertrand325.ProjectiveChart
public import Bertrand325.EllipticTorusHomeomorph

@[expose] public noncomputable section

open Set Filter Topology
open scoped LinearAlgebra.Projectivization

namespace Bertrand325.ProjectiveChart

open WeierstrassCurve

def cubicSet (W : WeierstrassCurve ℂ) : Set CP2 :=
  {p | W.toProjective.Equation p.rep}

abbrev CubicLocus (W : WeierstrassCurve ℂ) := cubicSet W

abbrev AffineLocus (W : WeierstrassCurve ℂ) :=
  {p : ℂ × ℂ // W.toAffine.Nonsingular p.1 p.2}

@[simp] theorem mem_cubicSet_mk (W : WeierstrassCurve ℂ) (v : V) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ cubicSet W ↔ W.toProjective.Equation v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change W.toProjective.Equation (Projectivization.mk ℂ v hv).rep ↔ _
  have h : (a : ℂ) • v = (Projectivization.mk ℂ v hv).rep := ha
  rw [← h, Projective.equation_smul v a.isUnit]

theorem isClosed_cubicSet (W : WeierstrassCurve ℂ) : IsClosed (cubicSet W) := by
  rw [← (Projectivization.isQuotientMap_mk' (K := ℂ) (V := V)).isCoinducing.isClosed_preimage]
  have hpre : Projectivization.mk' ℂ ⁻¹' cubicSet W =
      {v : NV | W.toProjective.Equation v.val} := by
    ext v
    exact mem_cubicSet_mk W v.val v.property
  rw [hpre]
  simp_rw [Projective.equation_iff]
  have h (i : Fin 3) : Continuous (fun v : NV => v.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  refine isClosed_eq (Continuous.sub ?_ ?_) continuous_const
  · exact ((((h 1).pow 2).mul (h 2)).add
      (((continuous_const.mul (h 0)).mul (h 1)).mul (h 2))).add
      ((continuous_const.mul (h 1)).mul ((h 2).pow 2))
  · exact ((((h 0).pow 3).add ((continuous_const.mul ((h 0).pow 2)).mul (h 2))).add
      ((continuous_const.mul (h 0)).mul ((h 2).pow 2))).add
      (continuous_const.mul ((h 2).pow 3))

def affineIntoCubic (W : WeierstrassCurve ℂ) (p : AffineLocus W) : CubicLocus W :=
  ⟨affPlane p.val, (mem_cubicSet_mk W (vecAff p.val) (vecAff_nonzero p.val)).2
    ((Projective.equation_some p.val.1 p.val.2).2 p.property.1)⟩

theorem isEmbedding_affineIntoCubic (W : WeierstrassCurve ℂ) :
    IsEmbedding (affineIntoCubic W) :=
  (isEmbedding_affPlane.comp IsEmbedding.subtypeVal).codRestrict _ (fun p =>
    (affineIntoCubic W p).property)

def infVec : V := ![0, 1, 0]
theorem infVec_nonzero : infVec ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 1)

def cubicInfinity (W : WeierstrassCurve ℂ) : CubicLocus W :=
  ⟨Projectivization.mk ℂ infVec infVec_nonzero,
    (mem_cubicSet_mk W infVec infVec_nonzero).2 Projective.equation_zero⟩

private theorem infinity_not_mem_zOpen (W : WeierstrassCurve ℂ) :
    (cubicInfinity W).val ∉ zOpen := by
  exact fun h => (mem_zOpen_mk infVec infVec_nonzero).1 h rfl

theorem cubic_eq_infinity_of_not_mem_zOpen {W : WeierstrassCurve ℂ}
    (p : CubicLocus W) (hp : p.val ∉ zOpen) : p = cubicInfinity W := by
  let v := p.val.rep
  have hv : v ≠ 0 := p.val.rep_ne_zero
  have he : W.toProjective.Equation v := p.property
  have hz : v 2 = 0 := Classical.not_not.mp hp
  have hx : v 0 = 0 := Projective.X_eq_zero_of_Z_eq_zero he hz
  apply Subtype.ext
  change p.val = Projectivization.mk ℂ infVec infVec_nonzero
  conv_lhs => rw [← Projectivization.mk_rep p.val]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨v 1, ?_⟩
  funext i
  fin_cases i
  · change v 1 * 0 = v 0
    rw [mul_zero, hx]
  · change v 1 * 1 = v 1
    exact mul_one _
  · change v 1 * 0 = v 2
    rw [mul_zero, hz]

theorem range_affineIntoCubic (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    Set.range (affineIntoCubic W) = ({cubicInfinity W} : Set (CubicLocus W))ᶜ := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    intro h
    have hp : affineIntoCubic W q = cubicInfinity W := Set.mem_singleton_iff.mp h
    exact infinity_not_mem_zOpen W (by
      rw [← hp]
      exact affPlane_mem_zOpen q.val)
  · intro h
    have hz : p.val ∈ zOpen := by
      by_contra hn
      exact h (Set.mem_singleton_iff.mpr (cubic_eq_infinity_of_not_mem_zOpen p hn))
    let q := (coordRatio 0 p.val, coordRatio 1 p.val)
    have hq : affPlane q = p.val := affPlane_ratio ⟨p.val, hz⟩
    have hp : affPlane q ∈ cubicSet W := by
      rw [hq]
      exact p.property
    have hE : W.toAffine.Equation q.1 q.2 :=
      (Projective.equation_some q.1 q.2).1
        ((mem_cubicSet_mk W (vecAff q) (vecAff_nonzero q)).1 hp)
    refine ⟨⟨q, Affine.equation_iff_nonsingular.mp hE⟩, Subtype.ext hq⟩

/-- The classical projective cubic carries the topology of the one-point
compactification of its nonsingular affine chart. -/
def affineOnePointToCubic (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    OnePoint (AffineLocus W) ≃ₜ CubicLocus W := by
  letI : T2Space CP2 := plane_t2
  letI : CompactSpace CP2 := plane_compact
  letI : CompactSpace (CubicLocus W) :=
    isCompact_iff_compactSpace.mp (isClosed_cubicSet W).isCompact
  exact OnePoint.equivOfIsEmbeddingOfRangeEq
    (cubicInfinity W) (affineIntoCubic W)
    (isEmbedding_affineIntoCubic W) (range_affineIntoCubic W)

@[simp] theorem affineOnePointToCubic_infty (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    affineOnePointToCubic W OnePoint.infty = cubicInfinity W := rfl

@[simp] theorem affineOnePointToCubic_coe (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (p : AffineLocus W) : affineOnePointToCubic W (p : OnePoint (AffineLocus W)) =
      affineIntoCubic W p := rfl

end Bertrand325.ProjectiveChart

namespace Bertrand325

/-- The true period torus with the usual projective analytic topology on its cubic. -/
def nomeTorusProjectiveHomeomorph (τ : UpperHalfPlane) :
    PeriodTorus (nomePeriodPair τ) ≃ₜ ProjectiveChart.CubicLocus (periodCubic (nomePeriodPair τ)) :=
  (nomeTorusHomeomorph τ).trans (ProjectiveChart.affineOnePointToCubic _)

@[simp] theorem nomeTorusProjectiveHomeomorph_zero (τ : UpperHalfPlane) :
    nomeTorusProjectiveHomeomorph τ 0 = ProjectiveChart.cubicInfinity (periodCubic (nomePeriodPair τ)) := by
  simp [nomeTorusProjectiveHomeomorph]

/-- Away from the poles, the homeomorphism is the usual projective class
`[℘(z) : ℘′(z)/2 : 1]` in the monic Weierstrass model. -/
theorem nomeTorusProjectiveHomeomorph_mk_of_not_mem (τ : UpperHalfPlane) (z : ℂ)
    (hz : z ∉ (nomePeriodPair τ).lattice) :
    nomeTorusProjectiveHomeomorph τ (QuotientAddGroup.mk z) =
      ProjectiveChart.affineIntoCubic (periodCubic (nomePeriodPair τ))
        ⟨⟨(nomePeriodPair τ).weierstrassP z, (nomePeriodPair τ).derivWeierstrassP z / 2⟩,
          weierstrass_point_nonsingular τ z hz⟩ := by
  let a : NomeAffineLocus τ :=
    ⟨⟨(nomePeriodPair τ).weierstrassP z, (nomePeriodPair τ).derivWeierstrassP z / 2⟩,
      weierstrass_point_nonsingular τ z hz⟩
  have ha : nomeTorusHomeomorph τ (QuotientAddGroup.mk z) = (a : OnePoint (NomeAffineLocus τ)) := by
    change (periodCubic (nomePeriodPair τ)).toAffine.nonsingularPointEquiv
      (nomeEllipticPoint τ z) = (a : OnePoint (NomeAffineLocus τ))
    rw [nomeEllipticPoint, dif_neg hz]
    rfl
  change ProjectiveChart.affineOnePointToCubic _ (nomeTorusHomeomorph τ (QuotientAddGroup.mk z)) =
    ProjectiveChart.affineIntoCubic _ a
  rw [ha, ProjectiveChart.affineOnePointToCubic_coe]

end Bertrand325
