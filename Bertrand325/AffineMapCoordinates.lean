module

public import Bertrand325.WeierstrassCalibrationCoordinates

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry

variable {R A K : Type} [CommRing R] [CommRing A] [Field K]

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
  have h := weierstrassChartInclusion_eval_coordinate J 2 _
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
theorem weierstrassAffineMap_pt_coordinates (a b : R) (c : R →+* A)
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

end Bertrand325
