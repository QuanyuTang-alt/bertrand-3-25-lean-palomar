module

public import Bertrand325.EllipticPeriodIntegrals
public import Bertrand325.EllipticProjectiveBetti
import OAI.NumberTheory.Transcendence.Geo.Betti.Prism
import Mathlib.Tactic.FunProp

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Betti
open OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals
open Path.Homotopic.Quotient
open scoped Topology

namespace Bertrand325

private theorem homologyOne_map_homotopic {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) :
    ((frameMap f).chainMap ℤ).H (-1) = ((frameMap g).chainMap ℤ).H (-1) := by
  apply AddMonoidHom.ext
  intro b
  apply homology1_ext ℤ
  intro A _ _ a
  rw [Frame.evalH_map, Frame.evalH_map, frameMap_pull, frameMap_pull, pull_H_homotopic h]

/-- Translation on the actual period torus by the coset of a complex number. -/
def periodTorusTranslate (L : PeriodPair) (z : ℂ) : C(PeriodTorus L, PeriodTorus L) where
  toFun x := QuotientAddGroup.mk z + x
  continuous_toFun := continuous_const.add continuous_id

private theorem periodTorusTranslate_homotopic (L : PeriodPair) (z : ℂ) :
    (periodTorusTranslate L z).Homotopic (ContinuousMap.id (PeriodTorus L)) := by
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => QuotientAddGroup.mk (((p.1 : ℝ) : ℂ) * z) + p.2
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · have hLine : Continuous (fun p : unitInterval × PeriodTorus L =>
        ((p.1 : ℝ) : ℂ) * z) := by fun_prop
    exact ((periodTorusCover L).continuous.comp hLine).add continuous_snd
  · intro x
    simp
  · intro x
    change QuotientAddGroup.mk (((1 : ℝ) : ℂ) * z) + x = QuotientAddGroup.mk z + x
    simp

/-- The translated period loop follows the straight line starting at `z` and
ending at `z + v` in the covering plane. -/
def torusShiftedPeriodLoop (L : PeriodPair) (z : ℂ) (v : L.lattice) :
    Path (periodTorusTranslate L z 0) (periodTorusTranslate L z 0) :=
  (torusPeriodLoop L v).map (periodTorusTranslate L z).continuous

theorem torusShiftedPeriodLoop_apply (L : PeriodPair) (z : ℂ) (v : L.lattice)
    (t : unitInterval) : torusShiftedPeriodLoop L z v t =
      QuotientAddGroup.mk (ellipticLine z v (t : ℝ)) := by
  change QuotientAddGroup.mk z + QuotientAddGroup.mk (((t : ℝ) : ℂ) * (v : ℂ)) = _
  rw [ellipticLine, QuotientAddGroup.mk_add]

/-- The Hurewicz class of a period loop is unchanged by translation of its
basepoint. This is equality in the actual singular first homology. -/
theorem hur_torusShiftedPeriodLoop (L : PeriodPair) (z : ℂ) (v : L.lattice) :
    hur ℤ (mk (torusShiftedPeriodLoop L z v)) = hur ℤ (mk (torusPeriodLoop L v)) := by
  rw [torusShiftedPeriodLoop, mk_map, ← chainMap_hur,
    homologyOne_map_homotopic (periodTorusTranslate_homotopic L z)]
  simp

abbrev nomeProjectiveCurve (τ : UpperHalfPlane) :=
  ProjectiveChart.CubicLocus (periodCubic (nomePeriodPair τ))

/-- The projective image of the point of the period torus lifted by `z`. -/
def nomeProjectivePeriodBase (τ : UpperHalfPlane) (z : ℂ) : nomeProjectiveCurve τ :=
  nomeTorusProjectiveHomeomorph τ (periodTorusTranslate (nomePeriodPair τ) z 0)

/-- The actual period loop on the projective cubic, based at the image of `z`. -/
def nomeProjectiveShiftedPeriodLoop (τ : UpperHalfPlane) (z : ℂ)
    (v : (nomePeriodPair τ).lattice) :
    Path (nomeProjectivePeriodBase τ z) (nomeProjectivePeriodBase τ z) :=
  (torusShiftedPeriodLoop (nomePeriodPair τ) z v).map (nomeTorusProjectiveHomeomorph τ).continuous

/-- In the affine chart the translated loop follows the very same Weierstrass
coordinates as the line along which the Kähler forms are integrated. -/
theorem nomeProjectiveShiftedPeriodLoop_apply (τ : UpperHalfPlane) (z : ℂ)
    (v : (nomePeriodPair τ).lattice) (t : unitInterval)
    (h : ellipticLine z v (t : ℝ) ∉ (nomePeriodPair τ).lattice) :
    nomeProjectiveShiftedPeriodLoop τ z v t =
      ProjectiveChart.affineIntoCubic (periodCubic (nomePeriodPair τ))
        ⟨⟨(nomePeriodPair τ).weierstrassP (ellipticLine z v (t : ℝ)),
          (nomePeriodPair τ).derivWeierstrassP (ellipticLine z v (t : ℝ)) / 2⟩,
          weierstrass_point_nonsingular τ _ h⟩ := by
  change nomeTorusProjectiveHomeomorph τ (torusShiftedPeriodLoop (nomePeriodPair τ) z v t) = _
  rw [torusShiftedPeriodLoop_apply]
  exact nomeTorusProjectiveHomeomorph_mk_of_not_mem τ _ h

/-- The affine starting position of the period loop does not change its
integral Betti coordinates on the actual projective cubic. -/
theorem nomeProjectiveShiftedPeriodLoop_coordinates (τ : UpperHalfPlane) (z : ℂ)
    (v : (nomePeriodPair τ).lattice) :
    nomeProjectiveIntegralHomology τ (hur ℤ (mk (nomeProjectiveShiftedPeriodLoop τ z v))) =
      (nomePeriodPair τ).latticeEquivProd v := by
  let e : C(PeriodTorus (nomePeriodPair τ), nomeProjectiveCurve τ) := nomeTorusProjectiveHomeomorph τ
  change nomeProjectiveIntegralHomology τ
    (hur ℤ (mk ((torusShiftedPeriodLoop (nomePeriodPair τ) z v).map e.continuous))) = _
  rw [mk_map _ e, ← chainMap_hur, hur_torusShiftedPeriodLoop, chainMap_hur]
  exact nomeProjectiveIntegralHomology_coordinates τ v

/-- The first pole-free path used in `ellipticTwoPeriods` as an integral singular
homology class of the projective cubic. -/
def nomeFirstPeriodCycle (τ : UpperHalfPlane) : homology ℤ (nomeProjectiveCurve τ) 1 :=
  let L := nomePeriodPair τ
  hur ℤ (mk (nomeProjectiveShiftedPeriodLoop τ (L.ω₂ / 2) ⟨L.ω₁, L.ω₁_mem_lattice⟩))

/-- The second pole-free path used in `ellipticTwoPeriods` as an integral singular
homology class of the projective cubic. -/
def nomeSecondPeriodCycle (τ : UpperHalfPlane) : homology ℤ (nomeProjectiveCurve τ) 1 :=
  let L := nomePeriodPair τ
  hur ℤ (mk (nomeProjectiveShiftedPeriodLoop τ (L.ω₁ / 2) ⟨L.ω₂, L.ω₂_mem_lattice⟩))

@[simp] theorem nomeFirstPeriodCycle_coordinates (τ : UpperHalfPlane) :
    nomeProjectiveIntegralHomology τ (nomeFirstPeriodCycle τ) = (1, 0) := by
  rw [nomeFirstPeriodCycle, nomeProjectiveShiftedPeriodLoop_coordinates]
  apply (nomePeriodPair τ).latticeEquivProd.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [(nomePeriodPair τ).latticeEquiv_symm_apply]
  simp

@[simp] theorem nomeSecondPeriodCycle_coordinates (τ : UpperHalfPlane) :
    nomeProjectiveIntegralHomology τ (nomeSecondPeriodCycle τ) = (0, 1) := by
  rw [nomeSecondPeriodCycle, nomeProjectiveShiftedPeriodLoop_coordinates]
  apply (nomePeriodPair τ).latticeEquivProd.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [(nomePeriodPair τ).latticeEquiv_symm_apply]
  simp

abbrev NomeKaehlerH1 (τ : UpperHalfPlane) :=
  EllipticKaehlerH1 ℂ (-(nomePeriodPair τ).g₂ / 4) (-(nomePeriodPair τ).g₃ / 4)

/-- The period pairing extends the two computed path integrals to the integral
Betti homology in the proved basis of pole-free period cycles. -/
def nomeBettiPeriodPairing (τ : UpperHalfPlane) :
    homology ℤ (nomeProjectiveCurve τ) 1 →+ (NomeKaehlerH1 τ →ₗ[ℂ] ℂ) where
  toFun b :=
    let coords := nomeProjectiveIntegralHomology τ b
    let periods := ellipticTwoPeriods (nomePeriodPair τ)
    coords.1 • ((LinearMap.fst ℂ ℂ ℂ).comp periods) +
      coords.2 • ((LinearMap.snd ℂ ℂ ℂ).comp periods)
  map_zero' := by simp
  map_add' b b' := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, add_zsmul]
    ac_rfl

/-- Pairing with the two integral Betti basis elements gives exactly the two
analytically computed path integrals. -/
theorem nomeBettiPeriodPairing_marked (τ : UpperHalfPlane) (a : NomeKaehlerH1 τ) :
    (nomeBettiPeriodPairing τ (nomeFirstPeriodCycle τ) a,
      nomeBettiPeriodPairing τ (nomeSecondPeriodCycle τ) a) = ellipticTwoPeriods (nomePeriodPair τ) a := by
  simp [nomeBettiPeriodPairing]

/-- Evaluation on the actual marked Betti cycles in the regular-form and
quasi-period form basis of the Kähler quotient. -/
theorem nomeBettiPeriodPairing_basis (τ : UpperHalfPlane) (c d : ℂ) :
    let L := nomePeriodPair τ
    let a := ellipticKaehlerBasisMap ℂ (-L.g₂ / 4) (-L.g₃ / 4)
      (isUnit_iff_ne_zero.mpr two_ne_zero) (nomeEllipticDiscriminantUnit τ) (c, d)
    (nomeBettiPeriodPairing τ (nomeFirstPeriodCycle τ) a,
      nomeBettiPeriodPairing τ (nomeSecondPeriodCycle τ) a) =
      (c * L.ω₁ + d * weierstrassQuasiPeriod L ⟨L.ω₁, L.ω₁_mem_lattice⟩,
        c * L.ω₂ + d * weierstrassQuasiPeriod L ⟨L.ω₂, L.ω₂_mem_lattice⟩) := by
  dsimp only
  rw [nomeBettiPeriodPairing_marked]
  exact ellipticTwoPeriods_basis _ _ _ c d

end Bertrand325
