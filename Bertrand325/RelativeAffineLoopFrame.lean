module

public import Bertrand325.RelativeAffineProbe
public import Bertrand325.MovingCalibratedBetti

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Module Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry unitInterval

variable {R : Type} [CommRing R] [IsNoetherianRing R]

/-- A Betti frame paired with the two prescribed oriented cycles in the
actual affine chart. -/
structure RelativeAffineLoopFrame (a d : R) (h2 : IsUnit (2 : R))
    (h6 : IsUnit (6 : R)) (hD : IsUnit (4*a^3+27*d^2))
    (b : (Sp R).pt ℂ) (τ : ℍ) (w : ℂ) where
  basis : Basis (Fin 2) ℚ ((Cell.single (weierstrassAffineSFT a d h2 hD)).HB b ℚ 1)
  loop (i : Fin 2) :
    (x : (SFT.anFunctor b).obj (weierstrassAffineSFT a d h2 hD)) × Path x x
  dual (i j : Fin 2) :
    cellLoopEvaluation (weierstrassAffineSFT a d h2 hD) b (loop i).2 ℚ (basis j) =
      if i = j then 1 else 0
  coordinates (i : Fin 2) (u : I) :
    let D := weierstrassCubicModel a d h6 hD
    let j := (cubicAffineSFTIso a d h2 h6 hD).inv.hom ≫ D.aff.ι
    j.pt ((loop i).2 u).val = D.e b (w * latticeRealCoordinates τ (torusStraightLift i u))

set_option backward.isDefEq.respectTransparency false in
/-- Duality with the actual shifted lattice loops gives flatness on the
whole compact path probe, using cohomology of the constant torus factor. -/
theorem relativeAffineLoopFrame_flat {T : Type} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (a d : R) (h2 : IsUnit (2 : R)) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4*a^3+27*d^2))
    (b : C(T, (Sp R).pt ℂ)) (τ : C(T, ℍ)) (w : C(T, ℂ))
    (h : ∀ t, (weierstrassCubicModel a d h6 hD).Pattern (b t) (τ t) (w t))
    (r : ∀ t, RelativeAffineLoopFrame a d h2 h6 hD (b t) (τ t) (w t)) (t₀ : T)
    (j : Fin 2) :
    let X := Cell.single (weierstrassAffineSFT a d h2 hD)
    ∃ z : X.probeB b ℚ 1, ∀ t, X.evB ℚ 1 b t rfl z = (r t).basis j := by
  let X := weierstrassAffineSFT a d h2 hD
  obtain ⟨e,he,hc⟩ := weierstrassAffineProbe_trivializes a d h2 h6 hD b τ w h
  apply probeDualStraightLoopBasis_flat X b e he t₀ (fun t => (r t).basis)
    (fun t => (r t).loop) (fun t => (r t).dual) ?_ j
  intro t i u
  let p := ((r t).loop i).2 u
  change (e ⟨(p.val,t),p.property⟩).2.val = _
  exact hc ⟨(p.val,t),p.property⟩ _ ((r t).coordinates i u)

set_option backward.isDefEq.respectTransparency false in
/-- The actual shifted lattice loops detect the integral cohomology
lattice in the affine geometric fiber. -/
theorem RelativeAffineLoopFrame.integralSpan
    {a d : R} {h2 : IsUnit (2 : R)} {h6 : IsUnit (6 : R)} {hD : IsUnit (4*a^3+27*d^2)}
    {b : (Sp R).pt ℂ} {τ : ℍ} {w : ℂ}
    (h : (weierstrassCubicModel a d h6 hD).Pattern b τ w)
    (r : RelativeAffineLoopFrame a d h2 h6 hD b τ w) :
    let X := Cell.single (weierstrassAffineSFT a d h2 hD)
    Submodule.span ℤ (Set.range r.basis) = LinearMap.range (X.castB b 1 ℤ ℚ) := by
  let X := weierstrassAffineSFT a d h2 hD
  let b₀ : C(PUnit, (Sp R).pt ℂ) := .const _ b
  let τ₀ : C(PUnit, ℍ) := .const _ τ
  let w₀ : C(PUnit, ℂ) := .const _ w
  obtain ⟨e,he,hc⟩ := weierstrassAffineProbe_trivializes a d h2 h6 hD b₀ τ₀ w₀ (fun _ => h)
  let g := probeFibreHomeomorph X b₀ e he PUnit.unit
  let k : C((SFT.anFunctor b).obj X, PuncturedUnitTorus) := ⟨g,g.continuous⟩
  have hg (i : Fin 2) (u : I) : (k ((r.loop i).2 u)).val =
      realTorusQuotient (torusStraightLift i u) := by
    let p := (r.loop i).2 u
    change (e ⟨(p.val,PUnit.unit),p.property⟩).2.val = _
    exact hc ⟨(p.val,PUnit.unit),p.property⟩ _ (r.coordinates i u)
  obtain ⟨hDiag,hOff⟩ := torusStraightLift_winding k r.loop hg
  exact singleCell_dualLoops_integralSpan X b r.basis r.loop
    (fun i => (torusCircleProjection i).comp k) r.dual hDiag hOff

end Bertrand325
