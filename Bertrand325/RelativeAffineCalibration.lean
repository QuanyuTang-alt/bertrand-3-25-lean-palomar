module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineWeierstrassCalibrationProbe

public import Bertrand325.RelativeAffineLoopFrame
public import Bertrand325.AffineCalibrationUniformized
public import Bertrand325.TransportCalibratedLoops
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Module PeriodPair Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry unitInterval Matrix

variable {R : Type} [CommRing R] [IsNoetherianRing R]

/-- A standard translate of each generator avoids zero on the real marked torus. -/
def straightCycleShift (τ : ℍ) (w : ℂ) (i : Fin 2) : ℂ :=
  if i = 0 then w/2 else w*(τ:ℂ)/2

theorem straightCycleShift_line (τ : ℍ) {w : ℂ} (hw : w ≠ 0) (i : Fin 2) (u : ℝ) :
    line (straightCycleShift τ w i) ((scalePair (stdPair τ) w hw).basis i) u =
      w * latticeRealCoordinates τ (torusStraightLift i u) := by
  fin_cases i
  · change line (straightCycleShift τ w 0) ((scalePair (stdPair τ) w hw).basis 0) u = _
    rw [PeriodPair.basis_zero]
    change w/2+(u:ℂ)*(w*(τ:ℂ)) = w*((u:ℂ)*(τ:ℂ)+(1/2:ℝ))
    push_cast
    ring
  · change line (straightCycleShift τ w 1) ((scalePair (stdPair τ) w hw).basis 1) u = _
    rw [PeriodPair.basis_one]
    change w*(τ:ℂ)/2+(u:ℂ)*(w*1) = w*((((1/2:ℝ):ℂ))*(τ:ℂ)+(u:ℂ))
    push_cast
    ring

theorem straightCycleLift_off_lattice (τ : ℍ) (i : Fin 2) (u : ℝ) :
    latticeRealCoordinates τ (torusStraightLift i u) ∉ lat τ := by
  fin_cases i
  · exact (shiftedCoordinateLoop_off_lattice τ u).1
  · exact (shiftedCoordinateLoop_off_lattice τ u).2

theorem straightCycleShift_off_lattice (τ : ℍ) {w : ℂ} (hw : w ≠ 0) (i : Fin 2) (u : ℝ) :
    let L := scalePair (stdPair τ) w hw
    line (straightCycleShift τ w i) (L.basis i) u ∉ L.lattice := by
  let k := scalePair_scale (stdPair τ) w hw
  dsimp only
  rw [straightCycleShift_line τ hw i u, k.mem]
  exact straightCycleLift_off_lattice τ i u

variable (a d : R) (h2 : IsUnit (2 : R)) (h6 : IsUnit (6 : R)) (hD : IsUnit (4*a^3+27*d^2))

/-- The fixed coefficient and sign conventions of the native relative
cubic give the matching absolute short model at a complex point. -/
theorem weierstrassCalibrationModel_matches
    (fEmb : R →+* ℂ) (τ : ℍ) (w : ℂ)
    (h : (weierstrassCubicModel a d h6 hD).Pattern (Sp.pt fEmb) τ w) :
    let s := weierstrassCalibrationModel (fEmb a) (fEmb d) (weierstrass_two_unit_map fEmb h2)
      (weierstrass_discriminant_unit_map fEmb hD)
    MatchesLattice s (RingHom.id ℂ) (scalePair (stdPair τ) w h.ne) := by
  let D := weierstrassCubicModel a d h6 hD
  let b := Sp.pt fEmb
  let L := scalePair (stdPair τ) w h.ne
  let k := scalePair_scale (stdPair τ) w h.ne
  constructor
  · rw [show L.g₂ = (D.pair b).g₂ from k.g₂.trans h.g₂.symm, D.pair₂]
    change b.eval (Sp.raw (-4*a)) = 4 * (-(fEmb a))
    rw [Sp.eval_raw, Sp.toRingHom_pt]
    simp only [map_mul,map_neg,map_ofNat]
    ring
  · rw [show L.g₃ = (D.pair b).g₃ from k.g₃.trans h.g₃.symm, D.pair₃]
    change b.eval (Sp.raw (-4*d)) = -4 * fEmb d
    rw [Sp.eval_raw, Sp.toRingHom_pt]
    simp only [map_mul,map_neg,map_ofNat]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- The calibrated affine loops specialize back to the actual relative
cell, preserving both the exact dual pairing and analytic coordinates. -/
def relativeAffineLoopFrame_of_calibrated
    (fEmb : R →+* ℂ) (τ : ℍ) (w : ℂ)
    (h : (weierstrassCubicModel a d h6 hD).Pattern (Sp.pt fEmb) τ w) :
    let L := scalePair (stdPair τ) w h.ne
    let s := weierstrassCalibrationModel (fEmb a) (fEmb d) (weierstrass_two_unit_map fEmb h2)
      (weierstrass_discriminant_unit_map fEmb hD)
    ∀ (r : (Cell.single (U s)).Frames (RingHom.id ℂ) 1 (Fin 2))
      (ℓ : Fin 2 → Loop s (RingHom.id ℂ))
      (_ : ∀ i j, affineLoopValue (ℓ i) ℚ (r.b j) = if i = j then 1 else 0)
      (_ : ∀ i, IsAffineLatticeLoop (ℓ i) L (straightCycleShift τ w i) (L.basis i)),
      RelativeAffineLoopFrame a d h2 h6 hD (Sp.pt fEmb) τ w := by
  intro L s r ℓ hLoop hCoords
  let b := Sp.pt fEmb
  let D := weierstrassCubicModel a d h6 hD
  let k := scalePair_scale (stdPair τ) w h.ne
  let u := weierstrassCalibrationCart a d fEmb h2 hD
  let hu := Cell.Along.isCart_singleCart u
  have e : (Sp.map fEmb).pt (Sp.pt (RingHom.id ℂ)) = b := by rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  let g := hu.pullBEquiv ℚ 1 e
  let c := r.b.map g.symm
  let loops (i : Fin 2) :
      (x : (SFT.anFunctor b).obj (weierstrassAffineSFT a d h2 hD)) × Path x x :=
    ⟨u.an e (ℓ i).1, (ℓ i).2.map (u.an e).continuous⟩
  refine ⟨c,loops, ?_,?_⟩
  · intro i j
    exact (cellLoopEvaluation_of_cart u e r.b (ℓ i).2 j).trans (hLoop i j)
  · intro i v
    let p := (ℓ i).2 v
    obtain ⟨hX,hY⟩ := (hCoords i).2 v
    change p.val.evalΓ (x s) = ℘[L] (line (straightCycleShift τ w i) (L.basis i) v) at hX
    change p.val.evalΓ (y s) = ℘'[L] (line (straightCycleShift τ w i) (L.basis i) v) / 2 at hY
    rw [straightCycleShift_line τ h.ne i (v:ℝ), k.X] at hX
    rw [straightCycleShift_line τ h.ne i (v:ℝ), k.Y] at hY
    change (u.hom ≫ (cubicAffineSFTIso a d h2 h6 hD).inv.hom ≫ D.aff.ι).pt p.val = _
    exact weierstrassCalibrationCart_uniformized a d fEmb h2 h6 hD τ w h _
      (straightCycleLift_off_lattice τ i v) p hX hY

end Bertrand325
