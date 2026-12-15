module

public import Bertrand325.EllipticSmooth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial

variable {R : Type} [CommRing R]

/-- The affine equation in the coordinates used by the upstream cubic. -/
def cubicAffineEquation (a b : R) : MvPolynomial (Fin 2) R :=
  X 1 ^ 2 - C 4 * (X 0 ^ 3 + C a * X 0 + C b)

def scaleCubicY (u : R) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval ![X 0, C u * X 1]

private theorem scaleCubicY_comp (u v : R) :
    (scaleCubicY u).comp (scaleCubicY v) = scaleCubicY (v * u) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [scaleCubicY, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    C_mul, mul_assoc]

private theorem scaleCubicY_one :
    scaleCubicY (1 : R) = AlgHom.id R (MvPolynomial (Fin 2) R) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [scaleCubicY]

def scaleCubicYEquiv (u : Rˣ) : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (scaleCubicY u) (scaleCubicY (↑u⁻¹))
    (by rw [scaleCubicY_comp, Units.inv_mul, scaleCubicY_one])
    (by rw [scaleCubicY_comp, Units.mul_inv, scaleCubicY_one])

theorem scaleCubicY_two_equation (a b : R) :
    scaleCubicY (2 : R) (cubicAffineEquation a b) = C 4 * ellipticAffineEquation a b := by
  have h4 : (C (2 : R) : MvPolynomial (Fin 2) R) ^ 2 = C 4 := by
    rw [← map_pow, show (2 : R) ^ 2 = 4 by ring]
  simp [scaleCubicY, cubicAffineEquation, ellipticAffineEquation, MvPolynomial.algebraMap_eq,
    mul_pow, h4] <;> ring

/-- Changing from y to 2y identifies the two affine coordinate algebras. -/
def cubicAffineRingEquiv (a b : R) (h₂ : IsUnit (2 : R)) :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {cubicAffineEquation a b}) ≃ₐ[R] EllipticAffineRing a b := by
  let e := scaleCubicYEquiv h₂.unit
  refine Ideal.quotientEquivAlg _ _ e ?_
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {ellipticAffineEquation a b} =
    Ideal.span {scaleCubicY (h₂.unit : R) (cubicAffineEquation a b)}
  rw [h₂.unit_spec, scaleCubicY_two_equation, Ideal.span_singleton_mul_left_unit]
  exact (show IsUnit (4 : R) by simpa only [show (2 : R) ^ 2 = 4 by ring] using h₂.pow 2).map C

end Bertrand325

