module

public import Bertrand325.EllipticBetti
public import Bertrand325.EllipticProjectiveTopology

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Betti
open OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

namespace Bertrand325

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def integralHomologyOneMap (f : C(X, Y)) : homology ℤ X 1 →+ homology ℤ Y 1 :=
  ((frameMap f).chainMap ℤ).H (-1)

theorem integralHomologyOneMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    integralHomologyOneMap (g.comp f) =
      (integralHomologyOneMap g).comp (integralHomologyOneMap f) := by
  simp [integralHomologyOneMap]

theorem integralHomologyOneMap_id :
    integralHomologyOneMap (ContinuousMap.id X) = AddMonoidHom.id _ := by
  simp [integralHomologyOneMap]

def integralHomologyOneHomeomorph (e : X ≃ₜ Y) :
    homology ℤ X 1 ≃+ homology ℤ Y 1 := by
  let f : C(X, Y) := e
  let g : C(Y, X) := e.symm
  have hgf : g.comp f = ContinuousMap.id X := by ext x; exact e.symm_apply_apply x
  have hfg : f.comp g = ContinuousMap.id Y := by ext y; exact e.apply_symm_apply y
  refine AddEquiv.ofBijective (integralHomologyOneMap f)
    (Function.bijective_iff_has_inverse.mpr ⟨integralHomologyOneMap g, ?_, ?_⟩)
  · intro x
    rw [← AddMonoidHom.comp_apply, ← integralHomologyOneMap_comp, hgf,
      integralHomologyOneMap_id, AddMonoidHom.id_apply]
  · intro y
    rw [← AddMonoidHom.comp_apply, ← integralHomologyOneMap_comp, hfg,
      integralHomologyOneMap_id, AddMonoidHom.id_apply]

/-- The integral Betti homology of the actual homogeneous Weierstrass cubic
in its analytic topology, in the two marked period coordinates. -/
def nomeProjectiveIntegralHomology (τ : UpperHalfPlane) :
    homology ℤ (ProjectiveChart.CubicLocus (periodCubic (nomePeriodPair τ))) 1 ≃+ (ℤ × ℤ) :=
  (integralHomologyOneHomeomorph (nomeTorusProjectiveHomeomorph τ)).symm.trans
    (periodTorusIntegralHomology (nomePeriodPair τ))

/-- The Betti class of the image of each marked period loop has the lattice
coordinates of its lifted endpoint. -/
theorem nomeProjectiveIntegralHomology_coordinates (τ : UpperHalfPlane)
    (v : (nomePeriodPair τ).lattice) :
    nomeProjectiveIntegralHomology τ
      (hur ℤ ((Path.Homotopic.Quotient.mk (torusPeriodLoop (nomePeriodPair τ) v)).map
        (nomeTorusProjectiveHomeomorph τ : C(PeriodTorus (nomePeriodPair τ), _)))) =
      (nomePeriodPair τ).latticeEquivProd v := by
  rw [← chainMap_hur]
  let e := integralHomologyOneHomeomorph (nomeTorusProjectiveHomeomorph τ)
  let a := hur ℤ (Path.Homotopic.Quotient.mk (torusPeriodLoop (nomePeriodPair τ) v))
  change periodTorusIntegralHomology (nomePeriodPair τ) (e.symm (e a)) = _
  rw [e.symm_apply_apply]
  exact periodTorusIntegralHomology_coordinates (nomePeriodPair τ) v

end Bertrand325
