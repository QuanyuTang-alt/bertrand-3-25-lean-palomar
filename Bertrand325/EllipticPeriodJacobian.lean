module

public import Bertrand325.EllipticGaussManin
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Matrix Filter
open scoped Topology

/-- Derivatives of the invariant-form row in the two coefficient directions,
in the marked de Rham basis and before dividing by eight times the
discriminant. -/
def ellipticInvariantFormDerivativeRows (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![gaussManinA a b 0 0, gaussManinA a b 0 1;
    gaussManinB a b 0 0, gaussManinB a b 0 1]

theorem ellipticInvariantFormDerivativeRows_det (a b : ℂ) :
    (ellipticInvariantFormDerivativeRows a b).det = 48 * gaussManinDiscriminant a b := by
  rw [Matrix.det_fin_two]
  simp [ellipticInvariantFormDerivativeRows, gaussManinA, gaussManinB, gaussManinDiscriminant]
  ring

/-- The Jacobian for the ordered first-row periods, acting on a column of
coefficient increments. -/
def ellipticInvariantPeriodDerivative (a b : ℂ) (Q : GL (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (((8 * gaussManinDiscriminant a b)⁻¹ • ellipticInvariantFormDerivativeRows a b) * Q.val)ᵀ

theorem ellipticInvariantPeriodDerivative_det_ne_zero (a b : ℂ) (Q : GL (Fin 2) ℂ)
    (hΔ : gaussManinDiscriminant a b ≠ 0) :
    (ellipticInvariantPeriodDerivative a b Q).det ≠ 0 := by
  rw [ellipticInvariantPeriodDerivative, Matrix.det_transpose, Matrix.det_mul,
    Matrix.det_smul, ellipticInvariantFormDerivativeRows_det]
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (mul_ne_zero (by norm_num) hΔ)))
      (mul_ne_zero (by norm_num) hΔ)) Q.det_ne_zero

/-- The two first-row period equations isolate the base point once the
comparison has the computed Gauss–Manin derivative at that point. -/
theorem ellipticInvariantPeriods_locally_injective
    (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (x : Fin 2 → ℂ) (Q : GL (Fin 2) ℂ)
    (hΔ : gaussManinDiscriminant (x 0) (x 1) ≠ 0)
    (hf : HasStrictFDerivAt f
      (ellipticInvariantPeriodDerivative (x 0) (x 1) Q).mulVecLin.toContinuousLinearMap x) :
    ∀ᶠ w in 𝓝 x, f w = f x → w = x := by
  let D := ellipticInvariantPeriodDerivative (x 0) (x 1) Q
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr
    (isUnit_iff_ne_zero.mpr (ellipticInvariantPeriodDerivative_det_ne_zero _ _ Q hΔ))
  let e : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
    (LinearEquiv.ofBijective D.mulVecLin
      ⟨Matrix.mulVec_injective_iff_isUnit.mpr hD,
        Matrix.mulVec_surjective_iff_isUnit.mpr hD⟩).toContinuousLinearEquiv
  have he : HasStrictFDerivAt f e.toContinuousLinearMap x := hf
  let g := he.toOpenPartialHomeomorph f
  have hx : x ∈ g.source := he.mem_toOpenPartialHomeomorph_source
  filter_upwards [g.open_source.mem_nhds hx] with w hw
  exact g.injOn hw hx

end Bertrand325
