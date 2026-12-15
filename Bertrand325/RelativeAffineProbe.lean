module

public import Bertrand325.WeierstrassCalibrationCoordinates
public import Bertrand325.WeierstrassAffineTrivialization
public import Bertrand325.WeierstrassConnectedFrame

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R] [IsNoetherianRing R]

/-- On the original relative affine cell, the moving analytic chart is
the product with the punctured real torus. -/
theorem weierstrassAffineProbe_trivializes {T : Type} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (a d : R) (h2 : IsUnit (2 : R)) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4*a^3+27*d^2))
    (b : C(T, (Sp R).pt ℂ)) (τ : C(T, ℍ)) (w : C(T, ℂ))
    (h : ∀ t, (weierstrassCubicModel a d h6 hD).Pattern (b t) (τ t) (w t)) :
    let X := weierstrassAffineSFT a d h2 hD
    let D := weierstrassCubicModel a d h6 hD
    let j := (cubicAffineSFTIso a d h2 h6 hD).inv.hom ≫ D.aff.ι
    ∃ e : (SFT.anProbe b).obj X ≃ₜ T × PuncturedUnitTorus,
      (∀ z, (e z).1 = z.val.2) ∧
      ∀ (z : (SFT.anProbe b).obj X) (x : ℝ × ℝ),
        j.pt z.val.1 = D.e (b z.val.2) (w z.val.2 * latticeRealCoordinates (τ z.val.2) x) →
        (e z).2.val = realTorusQuotient x := by
  let X := weierstrassAffineSFT a d h2 hD
  let D := weierstrassCubicModel a d h6 hD
  haveI : T2Space (D.space.X.pt ℂ) := cubic_t2Space D
  let j := (cubicAffineSFTIso a d h2 h6 hD).symm
  obtain ⟨e,he,hc⟩ := exists_affineCubicProbeTrivialization_coordinates D b τ w h
  let g := TopCat.homeoOfIso ((SFT.anProbe b).mapIso j)
  have hg (z : (SFT.anProbe b).obj X) : (g z).val = (j.hom.hom.pt z.val.1,z.val.2) := rfl
  refine ⟨g.trans e,fun z => ?_, fun z x hz => ?_⟩
  · exact (he (g z)).trans (congrArg Prod.snd (hg z))
  · apply hc (g z) x
    rw [hg]
    change D.aff.ι.pt (j.hom.hom.pt z.val.1) = _
    exact (Scheme.pt.pt_comp j.hom.hom D.aff.ι z.val.1).symm.trans hz

end Bertrand325
