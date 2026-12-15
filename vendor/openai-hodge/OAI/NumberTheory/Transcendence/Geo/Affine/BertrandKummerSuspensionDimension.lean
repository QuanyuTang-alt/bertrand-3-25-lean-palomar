module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Suspension
public import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.TopAffine

variable {K : Type} [Field K]

/-- The punctured line has relative dimension one, as an open in the affine line. -/
theorem kummerGm_rdim (x : (Gm K).X) : (Gm K).π.rdim x = 1 := by
  rw [(Gm.toA1 K).rdim_π x]
  simpa [A1.π_eq] using (Sp.chart_polynomial ((Gm.toA1 K).hom x)).rdim

/-- A smooth Kummer suspension with path-connected complex points has relative
dimension two. The open torus fixes the locally constant dimension. -/
theorem kummerSuspension_rdim (s : K →+* ℂ) {D : SchFT K} {d : D ⟶ Gm K}
    (S : Suspension d) [Smooth S.space.π]
    (hconnected : PathConnectedSpace (S.space.pt (Sp.pt s)))
    (x : S.space.X) : S.space.π.rdim x = 2 := by
  let : PathConnectedSpace (S.space.pt (Sp.pt s)) := hconnected
  let : PreconnectedSpace S.space.X :=
    (S.space.denseRange_geom (Sp.pt s)).preconnectedSpace
      (S.space.π.anSupport (Sp.pt s)).continuous
  let t : ((Gm K).prod (Gm K)).X :=
    (SFT.pair (Gm.sectionOf (1 : Kˣ)) (Gm.sectionOf (1 : Kˣ))).hom
      (IsLocalRing.closedPoint K)
  refine (S.space.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace x (S.k.hom t)).trans ?_
  rw [← S.k.rdim_π t, SFT.rdim_prod, kummerGm_rdim, kummerGm_rdim]

end Bertrand325

#print axioms Bertrand325.kummerGm_rdim
#print axioms Bertrand325.kummerSuspension_rdim
