module

public import Bertrand325.WeierstrassStraightLoopReadout
public import Bertrand325.WeierstrassBettiWinding
public import Bertrand325.WeierstrassConnectedFrame
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineWeierstrassCalibrationProbe
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory PeriodPair Module Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.Betti
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry unitInterval Matrix

variable {K : Type} [Field K]

/-- The ordinary and quasi-period calibration uses an integral Betti frame
on the actual affine chart. -/
theorem weierstrassIntegralCohomologyCalibration_of_chart
    [Cell.Frames.Existence] [Cell.Frames.PeriodBC] [Comparison] [QuasiTheory]
    (D : MixedTate.Elliptic.Cubic (Sp K)) (s : ShortWeierstrassModel K)
    (kEmb : K →+* ℂ) (τ : ℍ) (w : ℂ)
    (h : D.Pattern (Sp.pt kEmb) τ w)
    (ι : U s ⟶ D.space.openSub D.aff)
    (hRead : ∀ p : (U s).X.pt ℂ,
      let q := (ι.hom ≫ D.aff.ι).pt p
      q.eval D.x = p.evalΓ (x s) ∧ q.eval D.y = 2 * p.evalΓ (y s))
    (hm : MatchesLattice s kEmb (scalePair (stdPair τ) w h.ne))
    (quasi : Fin 2 → ℂ) (hquasi : Quasis (scalePair (stdPair τ) w h.ne) quasi) :
    let L := scalePair (stdPair τ) w h.ne
    ∃ r : (Cell.single (U s)).Frames kEmb 1 (Fin 2),
      IsAffineNormalizedBasis s r.d ∧ (r.period⁻¹).val = (quasiTable L quasi)ᵀ ∧
      Submodule.span ℤ (Set.range r.b) =
        LinearMap.range ((Cell.single (U s)).castB (Sp.pt kEmb) 1 ℤ ℚ) := by
  let L := scalePair (stdPair τ) w h.ne
  let b := Sp.pt kEmb
  let k := scalePair_scale (stdPair τ) w h.ne
  let z (i : Fin 2) : ℂ := if i = 0 then w / 2 else w * (τ : ℂ) / 2
  have hbasis (i : Fin 2) (u : ℝ) :
      line (z i) (L.basis i) u = w * latticeRealCoordinates τ (torusStraightLift i u) := by
    fin_cases i
    · change line (z 0) (L.basis 0) u = _
      rw [PeriodPair.basis_zero]
      change w/2+(u:ℂ)*(w*(τ:ℂ)) = w*((u:ℂ)*(τ:ℂ)+(1/2:ℝ))
      push_cast
      ring
    · change line (z 1) (L.basis 1) u = _
      rw [PeriodPair.basis_one]
      change w*(τ:ℂ)/2+(u:ℂ)*(w*1) = w*((((1/2:ℝ):ℂ))*(τ:ℂ)+(u:ℂ))
      push_cast
      ring
  have hmiss (i : Fin 2) (u : ℝ) : latticeRealCoordinates τ (torusStraightLift i u) ∉ lat τ := by
    fin_cases i
    · exact (shiftedCoordinateLoop_off_lattice τ u).1
    · exact (shiftedCoordinateLoop_off_lattice τ u).2
  have hz (i : Fin 2) (u : ℝ) : line (z i) (L.basis i) u ∉ L.lattice := by
    rw [hbasis, k.mem]
    exact hmiss i u
  obtain ⟨r,ℓ,hr,hPer,hLoop,hCoords⟩ :=
    affineEllipticCohomologyCalibrationWithLoops hm hquasi z hz
  refine ⟨r,hr,hPer,?_⟩
  let b₀ : C(PUnit, (Sp K).pt ℂ) := .const _ b
  let τ₀ : C(PUnit, ℍ) := .const _ τ
  let w₀ : C(PUnit, ℂ) := .const _ w
  haveI : T2Space (D.space.X.pt ℂ) := cubic_t2Space D
  obtain ⟨e,he,hCoord⟩ := exists_affineCubicProbeTrivialization_coordinates D b₀ τ₀ w₀ (fun _ => h)
  let j : C((SFT.anFunctor b).obj (U s), (SFT.anFunctor b).obj (D.space.openSub D.aff)) :=
    ((SFT.anFunctor b).map ι).hom
  let g : C((SFT.anFunctor b).obj (U s), PuncturedUnitTorus) :=
    (⟨probeFibreHomeomorph _ b₀ e he PUnit.unit,
      (probeFibreHomeomorph _ b₀ e he PUnit.unit).continuous⟩ :
        C((SFT.anFunctor b).obj (D.space.openSub D.aff), PuncturedUnitTorus)).comp j
  have hg (i : Fin 2) (u : I) :
      (g ((ℓ i).2 u)).val = realTorusQuotient (torusStraightLift i u) := by
    let p := (ℓ i).2 u
    let q := (D.space.openImm D.aff).hom.pt (j p).val
    have hq : D.space.π.pt q = b :=
      ((D.space.openImm D.aff).pt_over (j p).val).trans (j p).property
    have ha : q.support ∈ D.aff := by
      rw [show q.support = (D.space.openImm D.aff).hom (j p).val.support from Scheme.pt.support_pt ..]
      exact (j p).val.support.property
    have hA := hRead p.val
    dsimp only at hA
    change q.eval D.x = p.val.evalΓ (x s) ∧ q.eval D.y = 2 * p.val.evalΓ (y s) at hA
    obtain ⟨hX,hY⟩ := (hCoords i).2 u
    change p.val.evalΓ (x s) = ℘[L] (line (z i) (L.basis i) u) at hX
    change p.val.evalΓ (y s) = ℘'[L] (line (z i) (L.basis i) u) / 2 at hY
    rw [hbasis, k.X] at hX
    rw [hbasis, k.Y] at hY
    have hp' : q = D.e b (w * latticeRealCoordinates τ (torusStraightLift i u)) := by
      apply D.unique_point (hq.trans (D.π_e ..).symm) (v := ![_,_,1]) ?_ (D.rep_scaled h (hmiss i u))
      apply D.aff_local_iff.mpr
      refine ⟨ha,hA.1.trans hX,hA.2.trans ?_⟩
      rw [hY, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    exact hCoord ⟨((j p).val,PUnit.unit), (j p).property⟩ (torusStraightLift i u) hp'
  obtain ⟨hDiag,hOff⟩ := torusStraightLift_winding g ℓ hg
  exact singleCell_dualLoops_integralSpan (U s) b r.b ℓ
    (fun i => (torusCircleProjection i).comp g) hLoop hDiag hOff

end Bertrand325
