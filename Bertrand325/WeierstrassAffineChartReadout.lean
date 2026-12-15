module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
public import Bertrand325.WeierstrassCubicAffineScheme

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry
open MvPolynomial

/-- Evaluation on a point of an affine chart agrees with its coordinate
ring homomorphism. This uses the actual `fromSpec` of the affine open. -/
theorem affineOpen_eval_fromSpec {X : Scheme.{0}} {U : X.Opens} (hu : IsAffineOpen U)
    {K : Type} [Field K] (φ : Γ(X, U) →+* K) (r : Γ(X, U)) :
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
theorem weierstrassChartInclusion_eval_coordinate {R : Type} [CommRing R]
    (I : (weierstrassProjectivePlane R).IdealSheafData)
    (i : Fin 3) (q : MvPolynomial (Fin 2) R)
    (h : I.ideal (weierstrassPlaneChart R i) =
      Ideal.span {weierstrassChartCoordinates R i q})
    {K : Type} [Field K] (φ : (MvPolynomial (Fin 2) R ⧸ Ideal.span {q}) →+* K)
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
  rw [affineOpen_eval_fromSpec (show IsAffineOpen U.1 from U.2) (φ.comp ψ) (e r)]
  change φ (e'.symm (Ideal.Quotient.mk (I.ideal U) (e r))) = _
  rw [Ideal.quotientEquiv_symm_mk, e.symm_apply_apply]

private theorem eval_rawOf_of_comp {X Y : Scheme.{0}} {K : Type} [Field K]
    (f : X ⟶ Y) (x : X.pt K) (U : Y.Opens)
    (h : x.support ∈ f ⁻¹ᵁ U) (r : Γ(Y, U)) :
    (f.pt x).eval (Y.rawOf U r) = x.eval (X.rawOf (f ⁻¹ᵁ U) (f.app U r)) := by
  have h' : f x.support ∈ U := h
  rw [Scheme.pt.eval_pt, x.eval_def, x.eval_def, Scheme.Hom.rawMap_apply, Y.rawOf_apply _ h']
  exact congrArg x.evalOs
    ((f.mapOs_germOs U x.support h' r).trans (X.rawOf_apply _ h).symm)

set_option backward.isDefEq.respectTransparency false in
theorem cubicAffineChartInclusion_eval {R : Type} [CommRing R]
    (a b : R) (h6 : IsUnit (6 : R)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2))
    {K : Type} [Field K] (φ : (MvPolynomial (Fin 2) R ⧸ Ideal.span {cubicAffineEquation a b}) →+* K) :
    let D := weierstrassCubicModel a b h6 hD
    let x := (cubicAffineChartInclusion a b h6 hD).pt (Sp.pt φ)
    x.eval D.x = φ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) ∧
      x.eval D.y = φ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) := by
  let D := weierstrassCubicModel a b h6 hD
  let p := Sp.pt φ
  let x := (cubicAffineChartInclusion a b h6 hD).pt p
  let q := (cubicAffineChartInclusion a b h6 hD ≫ D.ideal.subschemeι).pt p
  let σ : weierstrassProjectivePlane R ⟶ PSpace (Fin 3) := prod.snd
  have hx : x.support ∈ D.aff := by
    have h : x.support ∈ Set.range (cubicAffineChartInclusion a b h6 hD) := ⟨p.support, rfl⟩
    rw [cubicAffineChartInclusion_range a b h6 hD] at h
    exact h
  have hq : q.support ∈ PSpace.relChart (Sp R) (2 : Fin 3) := hx
  have hs : σ.pt q = D.emb.pt x := by
    dsimp only [σ, q, x, Cubic.emb]
    simp only [← Scheme.pt.pt_comp, Category.assoc]
  have hread (j : Fin 2) :
      x.eval (D.r 2 ((2 : Fin 3).succAbove j)) = φ (Ideal.Quotient.mk _ (MvPolynomial.X j)) := by
    have he := weierstrassChartInclusion_eval_coordinate D.ideal 2 _
      (cubicAffineChartIdeal a b h6 hD) φ (MvPolynomial.X j)
    rw [weierstrassChartCoordinates_X] at he
    change q.eval ((weierstrassProjectivePlane R).rawOf (PSpace.relChart (Sp R) 2)
      (PSpace.relRatio (Sp R) 2 ((2 : Fin 3).succAbove j))) = _ at he
    have e := eval_rawOf_of_comp σ q (PSpace.chart (2 : Fin 3)) hq
      (PSpace.ratio 2 ((2 : Fin 3).succAbove j))
    rw [hs, Scheme.pt.eval_pt] at e
    exact e.trans he
  exact ⟨hread 0, hread 1⟩

set_option backward.isDefEq.respectTransparency false in
/-- For the checked affine scheme isomorphism, the upstream model
coordinates are exactly x and 2y on the shorter Weierstrass equation. -/
theorem cubicAffineSFTIso_eval {R : Type} [CommRing R] [IsNoetherianRing R]
    (a b : R) (h2 : IsUnit (2 : R)) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2))
    {K : Type} [Field K] (φ : EllipticAffineRing a b →+* K) :
    let D := weierstrassCubicModel a b h6 hD
    let x := ((cubicAffineSFTIso a b h2 h6 hD).inv.hom ≫ D.aff.ι).pt (Sp.pt φ)
    x.eval D.x = φ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) ∧
      x.eval D.y = 2 * φ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) := by
  let D := weierstrassCubicModel a b h6 hD
  let e := cubicAffineRingEquiv a b h2
  have hc : (cubicAffineSFTIso a b h2 h6 hD).inv.hom ≫ D.aff.ι =
      Sp.map e.toRingHom ≫ cubicAffineChartInclusion a b h6 hD := by
    change (Sp.map e.toRingHom ≫ (cubicAffineChartIso a b h6 hD).inv) ≫ D.aff.ι = _
    rw [Category.assoc]
    have h : (cubicAffineChartIso a b h6 hD).inv ≫ D.aff.ι =
        cubicAffineChartInclusion a b h6 hD := by
      unfold cubicAffineChartIso
      exact IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    rw [h]
  change (( (cubicAffineSFTIso a b h2 h6 hD).inv.hom ≫ D.aff.ι).pt (Sp.pt φ)).eval D.x = _ ∧
    (((cubicAffineSFTIso a b h2 h6 hD).inv.hom ≫ D.aff.ι).pt (Sp.pt φ)).eval D.y = _
  rw [hc, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt]
  obtain ⟨hx, hy⟩ := cubicAffineChartInclusion_eval a b h6 hD (φ.comp e.toRingHom)
  refine ⟨hx.trans ?_, hy.trans ?_⟩
  · change φ (Ideal.Quotient.mk _ (scaleCubicY (h2.unit : R) (MvPolynomial.X 0))) = _
    simp [scaleCubicY]
  · change φ (Ideal.Quotient.mk _ (scaleCubicY (h2.unit : R) (MvPolynomial.X 1))) = _
    have hconst : φ (Ideal.Quotient.mk (Ideal.span {ellipticAffineEquation a b})
        (MvPolynomial.C (2 : R))) = 2 :=
      map_ofNat (φ.comp ((Ideal.Quotient.mk (Ideal.span {ellipticAffineEquation a b})).comp C)) 2
    simp [scaleCubicY, hconst]

end Bertrand325
