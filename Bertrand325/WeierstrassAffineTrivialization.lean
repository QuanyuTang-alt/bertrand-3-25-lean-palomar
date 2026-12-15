module

public import Bertrand325.WeierstrassCubicTrivialization
public import Bertrand325.WeierstrassProbeTrivialization
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.An.Eval

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- The real two-torus with its identity removed. -/
abbrev PuncturedUnitTorus := {v : UnitAddCircle × UnitAddCircle // v ≠ 0}

private def puncturedUnitTorusProd (T : Type) [TopologicalSpace T] :
    (T × PuncturedUnitTorus) ≃ₜ {u : T × (UnitAddCircle × UnitAddCircle) // u.2 ≠ 0} where
  toFun u := ⟨(u.1, u.2.val), u.2.property⟩
  invFun u := (u.val.1, ⟨u.val.2, u.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {T : Type} [TopologicalSpace T]

private def openSubProbeHomeomorph (X : SFT S) (U : X.X.Opens) (b : C(T, S.pt ℂ)) :
    (SFT.anProbe b).obj (X.openSub U) ≃ₜ
      {u : T × X.X.pt ℂ // X.π.pt u.2 = b u.1 ∧ u.2.support ∈ U} := by
  let j := (X.openImm U).hom
  have hj : Set.range (j.pt : (X.openSub U).X.pt ℂ → _) =
      Scheme.pt.support ⁻¹' (U : Set X.X) := by
    rw [j.range_pt_support]
    exact congrArg (Set.preimage Scheme.pt.support) U.range_ι
  let g (u : (SFT.anProbe b).obj (X.openSub U)) :
      {v : T × X.X.pt ℂ // X.π.pt v.2 = b v.1 ∧ v.2.support ∈ U} :=
    ⟨(u.val.2, j.pt u.val.1), by
      constructor
      · exact ((X.openImm U).pt_over u.val.1).trans u.property
      · change j.pt u.val.1 ∈ Scheme.pt.support ⁻¹' (U : Set X.X)
        rw [← hj]
        exact ⟨u.val.1, rfl⟩⟩
  have he : IsEmbedding g := by
    have hmap : IsEmbedding (Prod.map id j.pt :
        T × (X.openSub U).X.pt ℂ → T × X.X.pt ℂ) :=
      IsEmbedding.id.prodMap j.isOpenEmbedding_pt.isEmbedding
    have hswap : IsEmbedding (Prod.swap :
        (X.openSub U).X.pt ℂ × T → T × (X.openSub U).X.pt ℂ) :=
      (Homeomorph.prodComm _ _).isEmbedding
    have hsub : IsEmbedding (fun u : (SFT.anProbe b).obj (X.openSub U) => u.val) := by
      change IsEmbedding (Subtype.val :
        {p : (X.openSub U).X.pt ℂ × T // (X.openSub U).π.pt p.1 = b p.2} → _)
      exact IsEmbedding.subtypeVal
    have hg : IsEmbedding (fun u => (g u).val) := (hmap.comp hswap).comp hsub
    exact hg.codRestrict {v | X.π.pt v.2 = b v.1 ∧ v.2.support ∈ U} (fun u => (g u).property)
  refine he.toHomeomorphOfSurjective ?_
  rintro ⟨⟨t, y⟩, hp, hy⟩
  have hmem : y ∈ Set.range (j.pt : (X.openSub U).X.pt ℂ → _) := by
    rw [hj]
    exact hy
  obtain ⟨x, rfl⟩ := hmem
  refine ⟨⟨(x, t), ((X.openImm U).pt_over x).symm.trans hp⟩, ?_⟩
  rfl

variable (C : Cubic S)

/-- Removing the zero of each torus in the projective trivialization
gives a trivialization of the actual affine scheme's probe. -/
theorem exists_affineCubicProbeTrivialization_coordinates
    [CompactSpace T] [T2Space T] [T2Space (C.space.X.pt ℂ)]
    (b : C(T, S.pt ℂ)) (τ : C(T, ℍ)) (w : C(T, ℂ))
    (h : ∀ t, C.Pattern (b t) (τ t) (w t)) :
    ∃ e : (SFT.anProbe b).obj (C.space.openSub C.aff) ≃ₜ T × PuncturedUnitTorus,
      (∀ y, (e y).1 = y.val.2) ∧
      ∀ (y : (SFT.anProbe b).obj (C.space.openSub C.aff)) (x : ℝ × ℝ),
        (C.space.openImm C.aff).hom.pt y.val.1 =
          C.e (b y.val.2) (w y.val.2 * latticeRealCoordinates (τ y.val.2) x) →
        (e y).2.val = realTorusQuotient x := by
  obtain ⟨e, he⟩ := exists_cubicProbeTrivialization C b τ w h
  have hp : ∀ u, u.2 ≠ 0 ↔ (e u).val.2.support ∈ C.aff := by
    rintro ⟨t, v⟩
    obtain ⟨x, rfl⟩ := realTorusQuotient_isOpenQuotientMap.surjective v
    change realTorusQuotient x ≠ 0 ↔ (e (t, realTorusQuotient x)).val.2.support ∈ C.aff
    rw [he, C.aff_e, (h t).mem]
    have hm : latticeRealCoordinates (τ t) x ∈ lat (τ t) ↔ realTorusQuotient x = 0 := by
      simpa [latticeRealCoordinates, realTorusQuotient_zero] using
        latticeRealCoordinates_sub_mem_iff (τ t) x (0, 0)
    exact (not_congr hm).symm
  have hbase : ∀ u, (e u).val.1 = u.1 := by
    rintro ⟨t, v⟩
    obtain ⟨x, rfl⟩ := realTorusQuotient_isOpenQuotientMap.surjective v
    exact congrArg Prod.fst (he t x)
  let k := e.subtype (p := fun u => u.2 ≠ 0) (q := fun y => y.val.2.support ∈ C.aff) hp
  let D := {u : T × C.space.X.pt ℂ // C.space.π.pt u.2 = b u.1 ∧ u.2.support ∈ C.aff}
  let r : {v : {u : T × C.space.X.pt ℂ // C.space.π.pt u.2 = b u.1} //
      v.val.2.support ∈ C.aff} ≃ₜ D :=
    { toFun := fun v => ⟨v.val.val, v.val.property, v.property⟩
      invFun := fun v => ⟨⟨v.val, v.property.1⟩, v.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let f := (puncturedUnitTorusProd T).trans (k.trans r)
  let j := openSubProbeHomeomorph C.space C.aff b
  have hf (u : T × PuncturedUnitTorus) : (f u).val.1 = u.1 :=
    hbase (u.1, u.2.val)
  refine ⟨j.trans f.symm, fun y => ?_, fun y x hy => ?_⟩
  · change (f.symm (j y)).1 = y.val.2
    rw [← hf (f.symm (j y)), f.apply_symm_apply]
    rfl
  · let u := f.symm (j y)
    change u.2.val = realTorusQuotient x
    have hval : (e (u.1, u.2.val)).val =
      (y.val.2, (C.space.openImm C.aff).hom.pt y.val.1) :=
      congrArg Subtype.val (f.apply_symm_apply (j y))
    have heq := hval.trans ((congrArg (Prod.mk y.val.2) hy).trans (he y.val.2 x).symm)
    exact congrArg Prod.snd (e.injective (Subtype.ext heq))

/-- The product trivialization of the affine scheme probe preserves the base. -/
theorem exists_affineCubicProbeTrivialization
    [CompactSpace T] [T2Space T] [T2Space (C.space.X.pt ℂ)]
    (b : C(T, S.pt ℂ)) (τ : C(T, ℍ)) (w : C(T, ℂ))
    (h : ∀ t, C.Pattern (b t) (τ t) (w t)) :
    ∃ e : (SFT.anProbe b).obj (C.space.openSub C.aff) ≃ₜ T × PuncturedUnitTorus,
      ∀ y, (e y).1 = y.val.2 := by
  obtain ⟨e, he, _⟩ := exists_affineCubicProbeTrivialization_coordinates C b τ w h
  exact ⟨e, he⟩

end Bertrand325
