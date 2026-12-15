module

public import Bertrand325.CalibrationCartCoordinates
public import Bertrand325.RelativeAffineProbe
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory PeriodPair UpperHalfPlane
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 420000 in
/-- The actual Cartesian affine coordinates identify its normalized
point with the analytic uniformization in the relative projective cubic. -/
theorem weierstrassCalibrationCart_uniformized
    (a d : R) (f : R →+* ℂ) (h2 : IsUnit (2 : R)) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4*a^3+27*d^2)) (τ : ℍ) (w : ℂ)
    (h : (weierstrassCubicModel a d h6 hD).Pattern (Sp.pt f) τ w)
    (z : ℂ) (hz : z ∉ lat τ) :
    let s := weierstrassCalibrationModel (f a) (f d) (weierstrass_two_unit_map f h2)
      (weierstrass_discriminant_unit_map f hD)
    let C := weierstrassCubicModel a d h6 hD
    let u := weierstrassCalibrationCart a d f h2 hD
    ∀ (p : (SFT.anFunctor (Sp.pt (RingHom.id ℂ))).obj (U s)),
      p.val.evalΓ (x s) = ℘[stdPair τ] z / w^2 →
      p.val.evalΓ (y s) = (℘'[stdPair τ] z / w^3) / 2 →
      (u.hom ≫ (cubicAffineSFTIso a d h2 h6 hD).inv.hom ≫ C.aff.ι).pt p.val =
        C.e (Sp.pt f) (w*z) := by
  intro s C u p hX hY
  let X := weierstrassAffineSFT a d h2 hD
  let j : X ⟶ C.space.openSub C.aff := (cubicAffineSFTIso a d h2 h6 hD).inv
  let g := C.space.openImm C.aff
  let y' : (C.space.openSub C.aff).X.pt ℂ := j.hom.pt (u.hom.pt p.val)
  let q : C.space.X.pt ℂ := g.hom.pt y'
  have hq : C.space.π.pt q = Sp.pt f := by
    refine (g.pt_over y').trans ((j.pt_over _).trans ?_)
    have e : (Sp.map f).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt f := by
      rw [Sp.map_pt,Sp.toRingHom_pt,RingHom.id_comp]
    exact (u.an e p).property
  have ha : q.support ∈ C.aff := by
    change (g.hom.pt y').support ∈ C.aff
    rw [Scheme.pt.support_pt]
    exact y'.support.property
  have he : (u.hom ≫ (cubicAffineSFTIso a d h2 h6 hD).inv.hom ≫ C.aff.ι).pt p.val = q := by
    change (u.hom ≫ j.hom ≫ g.hom).pt p.val = _
    rw [Scheme.pt.pt_comp,Scheme.pt.pt_comp]
  rw [he]
  have hA := weierstrassCalibrationCart_cubic_coordinates a d f h2 h6 hD p.val
  dsimp only at hA
  rw [he] at hA
  apply C.unique_point (hq.trans (C.π_e ..).symm) (v := ![_,_,1]) ?_ (C.rep_scaled h hz)
  apply C.aff_local_iff.mpr
  refine ⟨ha,hA.1.trans hX,hA.2.trans ?_⟩
  rw [hY, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]

end Bertrand325
