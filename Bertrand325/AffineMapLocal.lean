module

public import Bertrand325.WeierstrassAffineRingCart
public import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry

variable {R A K : Type} [CommRing R] [CommRing A] [CommRing K] [IsLocalRing K]

/-- Evaluation on a point of an affine chart agrees with its coordinate
ring homomorphism. This uses the actual `fromSpec` of the affine open. -/
private theorem affineOpen_eval_fromSpec_local {X : Scheme.{0}} {U : X.Opens} (hu : IsAffineOpen U)
     (φ : Γ(X, U) →+* K) (r : Γ(X, U)) :
    (hu.fromSpec.pt (Sp.pt φ)).eval (X.rawOf U r) = φ r := by
  let x := hu.fromSpec.pt (Sp.pt φ)
  have hx : ⊤ ≤ x.hom ⁻¹ᵁ U := by
    intro t _
    change hu.fromSpec (Sp.map φ t) ∈ U
    have ht : hu.fromSpec (Sp.map φ t) ∈ hu.fromSpec.opensRange :=
      Scheme.Hom.mem_opensRange.mpr ⟨Sp.map φ t, rfl⟩
    rw [hu.opensRange_fromSpec] at ht
    exact ht
  have hf : Spec.map (x.hom.appLE U ⊤ hx) =
      Spec.map (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv) := by
    apply (cancel_mono hu.fromSpec).mp
    rw [hu.SpecMap_appLE_fromSpec x.hom (isAffineOpen_top _) hx,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, Spec.map_comp, Category.assoc]
    rfl
  have h : x.hom.appLE U ⊤ hx =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
    Quiver.Hom.op_inj (Scheme.Spec.map_injective hf)
  change x.eval (X.rawOf U r) = φ r
  rw [x.eval_rawOf_appLE U hx r, h]
  exact Sp.global.symm_apply_apply (φ r)

set_option backward.isDefEq.respectTransparency false in
/-- The usual ratio functions are the two chosen affine coordinates on
the actual scheme chart, read on field-valued points. -/
private theorem weierstrassChartInclusion_eval_coordinate_local 
    (I : (weierstrassProjectivePlane R).IdealSheafData)
    (i : Fin 3) (q : MvPolynomial (Fin 2) R)
    (h : I.ideal (weierstrassPlaneChart R i) =
      Ideal.span {weierstrassChartCoordinates R i q})
     (φ : (MvPolynomial (Fin 2) R ⧸ Ideal.span {q}) →+* K)
    (r : MvPolynomial (Fin 2) R) :
    ((weierstrassChartInclusion I i q h ≫ I.subschemeι).pt (Sp.pt φ)).eval
      ((weierstrassProjectivePlane R).rawOf (weierstrassPlaneChart R i).1
        (weierstrassChartCoordinates R i r)) = φ (Ideal.Quotient.mk (Ideal.span {q}) r) := by
  let U := weierstrassPlaneChart R i
  let e := weierstrassChartCoordinates R i
  let e' := Ideal.quotientEquiv (Ideal.span {q}) (I.ideal U) e (by
    change I.ideal U = (Ideal.span {q}).map e.toRingHom
    rw [h, Ideal.map_span, Set.image_singleton]
    rfl)
  let ψ := e'.symm.toRingHom.comp (Ideal.Quotient.mk (I.ideal U))
  have he : (weierstrassChartSpectrumIso I i q h).hom = Sp.map e'.symm.toRingHom := rfl
  have hf : weierstrassChartInclusion I i q h ≫ I.subschemeι =
      Sp.map ψ ≫ U.2.fromSpec := by
    rw [weierstrassChartInclusion_comp_ambient, he]
    change Sp.map e'.symm.toRingHom ≫ Sp.map (Ideal.Quotient.mk (I.ideal U)) ≫ U.2.fromSpec = _
    rw [← Category.assoc, ← Sp.map_comp]
  rw [hf, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt]
  rw [affineOpen_eval_fromSpec_local (show IsAffineOpen U.1 from U.2) (φ.comp ψ) (e r)]
  change φ (e'.symm (Ideal.Quotient.mk (I.ideal U) (e r))) = _
  rw [Ideal.quotientEquiv_symm_mk, e.symm_apply_apply]

private theorem eval_rawRatio_projective {X Y : Scheme.{0}}
    (f : X ⟶ Y) (x : X.pt K) (U : Y.Opens)
    (h : x.support ∈ f ⁻¹ᵁ U) (r : Γ(Y,U)) :
    (f.pt x).eval (Y.rawOf U r) = x.eval (X.rawOf (f ⁻¹ᵁ U) (f.app U r)) := by
  have h' : f x.support ∈ U := h
  rw [Scheme.pt.eval_pt,x.eval_def,x.eval_def,Scheme.Hom.rawMap_apply,Y.rawOf_apply _ h']
  exact congrArg x.evalOs ((f.mapOs_germOs U x.support h' r).trans (X.rawOf_apply _ h).symm)

private def affinePlanePoint (a b : R) : Sp (EllipticAffineRing a b) ⟶ PSpace (Fin 3) :=
  weierstrassAffineChartInclusion a b ≫ (weierstrassProjectiveIdeal a b).subschemeι ≫ prod.snd

private def affinePlaneRatio (j : Fin 2) : (PSpace (Fin 3)).Raw :=
  (PSpace (Fin 3)).rawOf (PSpace.chart 2) (PSpace.ratio 2 ((2 : Fin 3).succAbove j))

set_option backward.isDefEq.respectTransparency false in
private theorem affinePlanePoint_eval_ratio (a b : R)
    (φ : EllipticAffineRing a b →+* K) (j : Fin 2) :
    ((affinePlanePoint a b).pt (Sp.pt φ)).eval (affinePlaneRatio j) =
      φ (Ideal.Quotient.mk _ (MvPolynomial.X j)) := by
  let Y := weierstrassProjectivePlane R
  let U := PSpace.relChart (Sp R) (2 : Fin 3)
  let J := weierstrassProjectiveIdeal a b
  let f : Y ⟶ PSpace (Fin 3) := prod.snd
  let p := (weierstrassAffineChartInclusion a b ≫ J.subschemeι).pt (Sp.pt φ)
  have hp : p.support ∈ U := by
    rw [Scheme.pt.support_pt]
    change (weierstrassAffineChartInclusion a b) (Sp.pt φ).support ∈ J.subschemeι ⁻¹ᵁ U
    rw [← weierstrassAffineChartInclusion_range a b]
    exact Scheme.Hom.mem_opensRange.mpr ⟨(Sp.pt φ).support,rfl⟩
  have h := weierstrassChartInclusion_eval_coordinate_local J 2 _
    (weierstrassProjectiveIdeal_affineChart a b) φ (MvPolynomial.X j)
  rw [weierstrassChartCoordinates_X] at h
  have he := eval_rawRatio_projective f p (PSpace.chart (2 : Fin 3)) hp
    (PSpace.ratio 2 ((2 : Fin 3).succAbove j))
  change ((affinePlanePoint a b).pt (Sp.pt φ)).eval (affinePlaneRatio j) = _
  have hcomp : (affinePlanePoint a b).pt (Sp.pt φ) = f.pt p := by
    unfold affinePlanePoint
    rw [← Category.assoc,Scheme.pt.pt_comp]
  rw [hcomp]
  exact he.trans h

set_option backward.isDefEq.respectTransparency false in
/-- The actual Cartesian affine morphism preserves both affine
coordinates; it is the coefficient change at the scheme level. -/
theorem weierstrassAffineMap_pt_coordinates_local (a b : R) (c : R →+* A)
    (φ : EllipticAffineRing (c a) (c b) →+* K) (j : Fin 2) :
    ((weierstrassAffineMap a b c).pt (Sp.pt φ)).toRingHom
      (Ideal.Quotient.mk _ (MvPolynomial.X j)) = φ (Ideal.Quotient.mk _ (MvPolynomial.X j)) := by
  let g := weierstrassAffineMap a b c
  let φ' := (g.pt (Sp.pt φ)).toRingHom
  have hg :
      g ≫ weierstrassAffineChartInclusion a b =
        weierstrassAffineChartInclusion (c a) (c b) ≫ weierstrassProjectiveMap a b c := by
    unfold g weierstrassAffineMap
    exact IsOpenImmersion.lift_fac _ _ _
  have hp : weierstrassProjectiveMap a b c ≫ (weierstrassProjectiveIdeal a b).subschemeι ≫
      (prod.snd : weierstrassProjectivePlane R ⟶ _) =
      (weierstrassProjectiveIdeal (c a) (c b)).subschemeι ≫ prod.snd := by
    rw [← Category.assoc,weierstrassProjectiveMap_comp_plane,Category.assoc,prod.map_snd,
      Category.comp_id]
  have h₁ : g ≫ affinePlanePoint a b = affinePlanePoint (c a) (c b) := by
    unfold affinePlanePoint
    rw [← Category.assoc,← Category.assoc,hg]
    simp only [Category.assoc,hp]
  have h₂ : (affinePlanePoint a b).pt (Sp.pt φ') =
      (affinePlanePoint (c a) (c b)).pt (Sp.pt φ) := by
    rw [show Sp.pt φ' = g.pt (Sp.pt φ) from Sp.pt_toRingHom _, ← Scheme.pt.pt_comp, h₁]
  rw [← affinePlanePoint_eval_ratio a b φ' j,
    ← affinePlanePoint_eval_ratio (c a) (c b) φ j, h₂]


set_option maxHeartbeats 2500000 in
/-- The map obtained by restriction of the proper family and the map
induced by the explicit affine polynomial specialization coincide. -/
theorem weierstrassAffineMap_eq_ring_specialization (a b : R) (f : R →+* A) :
    weierstrassAffineMap a b f = Sp.map (ellipticAffineSpecialization f a b) := by
  apply Scheme.Hom.ext_local_pt
  intro K _ _ x
  let U := EllipticAffineRing a b
  let V := EllipticAffineRing (f a) (f b)
  let g := ellipticAffineSpecialization f a b
  let u := weierstrassAffineMap a b f
  let v := Sp.map g
  apply Sp.ptEquiv.injective
  change (u.pt x).toRingHom = (v.pt x).toRingHom
  have hu : u ≫ Sp.map (algebraMap R U) = Sp.map (algebraMap A V) ≫ Sp.map f :=
    (weierstrassAffineStructure_baseChange a b f).w
  have hv : v ≫ Sp.map (algebraMap R U) = Sp.map (algebraMap A V) ≫ Sp.map f := by
    dsimp only [v, g, U, V]
    rw [← Sp.map_comp, ← Sp.map_comp, ellipticAffineSpecialization_square]
  have hp : (Sp.map (algebraMap R U)).pt (u.pt x) =
      (Sp.map (algebraMap R U)).pt (v.pt x) := by
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, hu, hv]
  let I := Ideal.span ({ellipticAffineEquation a b} : Set (MvPolynomial (Fin 2) R))
  have hh : ((u.pt x).toRingHom).comp (Ideal.Quotient.mk I) =
      ((v.pt x).toRingHom).comp (Ideal.Quotient.mk I) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have e := congrArg (fun p : (Sp R).pt K => p.toRingHom r) hp
      change (u.pt x).toRingHom (algebraMap R U r) =
        (v.pt x).toRingHom (algebraMap R U r)
      simpa only [Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply] using e
    · intro j
      let x' := x.toRingHom
      have h := weierstrassAffineMap_pt_coordinates_local a b f x' j
      rw [Sp.pt_toRingHom] at h
      change (u.pt x).toRingHom (Ideal.Quotient.mk I (X j)) =
        (v.pt x).toRingHom (Ideal.Quotient.mk I (X j))
      rw [h, show (v.pt x).toRingHom = x'.comp g by
        change ((Sp.map g).pt x).toRingHom = x.toRingHom.comp g
        conv_lhs => rw [← Sp.pt_toRingHom x, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]]
      rw [RingHom.comp_apply, ellipticAffineSpecialization_mk, map_X]
  apply RingHom.ext
  intro y
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact DFunLike.congr_fun hh P

end Bertrand325
