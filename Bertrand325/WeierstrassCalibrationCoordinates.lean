module

public import Bertrand325.WeierstrassAffineFrameBaseChange
public import Bertrand325.WeierstrassAffineChartReadout

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open scoped AlgebraicGeometry

variable {K : Type} [Field K]

set_option backward.isDefEq.respectTransparency false in
/-- The usual calibration chart can be read in the actual cubic with the
same abscissa and doubled ordinate. -/
theorem weierstrassCalibrationChartIso_eval (a b : K) (h2 : IsUnit (2 : K))
    (h6 : IsUnit (6 : K)) (hD : IsUnit (4*a^3+27*b^2))
    (p : (U (weierstrassCalibrationModel a b h2 hD)).X.pt ℂ) :
    let D := weierstrassCubicModel a b h6 hD
    let s := weierstrassCalibrationModel a b h2 hD
    let q := ((weierstrassCalibrationChartIso a b h2 hD).hom.hom ≫
      (cubicAffineSFTIso a b h2 h6 hD).inv.hom ≫ D.aff.ι).pt p
    q.eval D.x = p.evalΓ (x s) ∧ q.eval D.y = 2 * p.evalΓ (y s) := by
  let D := weierstrassCubicModel a b h6 hD
  let s := weierstrassCalibrationModel a b h2 hD
  let e := weierstrassCalibrationRingEquiv a b h2 hD
  let p' : (Sp (A s)).pt ℂ := p
  have hp : Sp.pt (p'.toRingHom.comp e.toRingHom) =
      (weierstrassCalibrationChartIso a b h2 hD).hom.hom.pt p := by
    change Sp.pt (p'.toRingHom.comp e.toRingHom) = (Sp.map e.toRingHom).pt p'
    exact (Sp.map_pt e.toRingHom p').symm
  have hxy := cubicAffineSFTIso_eval a b h2 h6 hD (p'.toRingHom.comp e.toRingHom)
  dsimp only at hxy
  change (((weierstrassCalibrationChartIso a b h2 hD).hom.hom ≫
      (cubicAffineSFTIso a b h2 h6 hD).inv.hom ≫ D.aff.ι).pt p).eval D.x = _ ∧ _
  rw [Scheme.pt.pt_comp,← hp]
  refine ⟨hxy.1.trans ?_, hxy.2.trans ?_⟩
  · change p.toRingHom (e (Ideal.Quotient.mk _ (MvPolynomial.X 0))) = p.evalΓ (x s)
    rw [weierstrassCalibrationRingEquiv_x]
    exact (Scheme.pt.evalΓ_global p _).symm
  · change 2 * p.toRingHom (e (Ideal.Quotient.mk _ (MvPolynomial.X 1))) = 2 * p.evalΓ (y s)
    rw [weierstrassCalibrationRingEquiv_y]
    exact congrArg (fun x : ℂ => 2*x) (Scheme.pt.evalΓ_global p _).symm

end Bertrand325
