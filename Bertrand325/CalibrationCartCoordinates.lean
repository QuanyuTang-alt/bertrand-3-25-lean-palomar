module

public import Bertrand325.AffineMapCoordinates

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open scoped AlgebraicGeometry

variable {R K : Type} [CommRing R] [IsNoetherianRing R] [Field K]

set_option backward.isDefEq.respectTransparency false in
/-- The analytification of the actual Cartesian affine specialization
preserves the affine coordinates before reading the doubled ordinate
in the moving cubic. -/
theorem weierstrassCalibrationCart_cubic_coordinates
    (a d : R) (c : R →+* K) (h2 : IsUnit (2 : R)) (h6 : IsUnit (6 : R))
    (hd : IsUnit (4*a^3+27*d^2))
    (p : (U (weierstrassCalibrationModel (c a) (c d)
      (weierstrass_two_unit_map c h2) (weierstrass_discriminant_unit_map c hd))).X.pt ℂ) :
    let s := weierstrassCalibrationModel (c a) (c d) (weierstrass_two_unit_map c h2)
      (weierstrass_discriminant_unit_map c hd)
    let C := weierstrassCubicModel a d h6 hd
    let u := weierstrassCalibrationCart a d c h2 hd
    let z := (u.hom ≫ (cubicAffineSFTIso a d h2 h6 hd).inv.hom ≫ C.aff.ι).pt p
    z.eval C.x = p.evalΓ (x s) ∧ z.eval C.y = 2 * p.evalΓ (y s) := by
  let h2' := weierstrass_two_unit_map c h2
  let hD' := weierstrass_discriminant_unit_map c hd
  let s := weierstrassCalibrationModel (c a) (c d) h2' hD'
  let C := weierstrassCubicModel a d h6 hd
  let u := weierstrassCalibrationCart a d c h2 hd
  let α := (weierstrassCalibrationChartIso (c a) (c d) h2' hD').hom
  let g := weierstrassAffineMap a d c
  let j := (cubicAffineSFTIso a d h2 h6 hd).inv.hom ≫ C.aff.ι
  let p' : (Sp (A s)).pt ℂ := p
  let e := weierstrassCalibrationRingEquiv (c a) (c d) h2' hD'
  let φ := p'.toRingHom.comp e.toRingHom
  have hφ : Sp.pt φ = α.hom.pt p := by
    change Sp.pt (p'.toRingHom.comp e.toRingHom) = (Sp.map e.toRingHom).pt p'
    exact (Sp.map_pt e.toRingHom p').symm
  have hz : (u.hom ≫ j).pt p = j.pt (g.pt (Sp.pt φ)) := by
    change ((α.hom ≫ g) ≫ j).pt p = _
    rw [Category.assoc,Scheme.pt.pt_comp,Scheme.pt.pt_comp,hφ]
  have hxy := cubicAffineSFTIso_eval a d h2 h6 hd ((g.pt (Sp.pt φ)).toRingHom)
  dsimp only at hxy ⊢
  change ((u.hom ≫ j).pt p).eval C.x = _ ∧ ((u.hom ≫ j).pt p).eval C.y = _
  rw [hz]
  have hj : Sp.pt ((g.pt (Sp.pt φ)).toRingHom) = g.pt (Sp.pt φ) := Sp.pt_toRingHom _
  rw [← hj]
  change (j.pt (Sp.pt ((g.pt (Sp.pt φ)).toRingHom))).eval C.x = _ ∧
    (j.pt (Sp.pt ((g.pt (Sp.pt φ)).toRingHom))).eval C.y = _
  refine ⟨hxy.1.trans ?_,hxy.2.trans ?_⟩
  · rw [weierstrassAffineMap_pt_coordinates a d c φ 0]
    change p'.toRingHom (e (Ideal.Quotient.mk _ (MvPolynomial.X 0))) = p.evalΓ (x s)
    rw [weierstrassCalibrationRingEquiv_x]
    exact (Scheme.pt.evalΓ_global p _).symm
  · rw [weierstrassAffineMap_pt_coordinates a d c φ 1]
    change 2 * p'.toRingHom (e (Ideal.Quotient.mk _ (MvPolynomial.X 1))) = 2 * p.evalΓ (y s)
    rw [weierstrassCalibrationRingEquiv_y]
    exact congrArg (fun y : ℂ => 2*y) (Scheme.pt.evalΓ_global p _).symm

end Bertrand325
