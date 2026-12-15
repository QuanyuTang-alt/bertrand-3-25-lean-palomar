module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial

variable {R : Type*} [CommRing R]

/-- The polynomial on the right of the manuscript's equation (y^2=f(x)). -/
def gaussManinCubic (a b : R) : R[X] := C 4 * X ^ 3 - C a * X - C b

/-- The denominator of the Gauss–Manin coefficients is the Weierstrass
discriminant, with an integral normalization of the matrices below. -/
def gaussManinDiscriminant (a b : R) : R := a ^ 3 - 27 * b ^ 2

/-- Eight times the discriminant times the connection matrix for (g_2).
The basis is (dx/y,-x,dx/y), in this order. -/
def gaussManinA (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![-2 * a ^ 2, 36 * b; -3 * a * b, 2 * a ^ 2]

/-- Eight times the discriminant times the connection matrix for (g_3). -/
def gaussManinB (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![36 * b, -24 * a; 2 * a ^ 2, -36 * b]

/-- Numerators of the primitives in the (g_2) connection calculation. -/
def gaussManinPrimitiveA (a b : R) : Fin 2 → R[X] :=
  ![C (-12 * a * b) - C (4 * a ^ 2) * X + C (72 * b) * X ^ 2,
    C (-18 * b ^ 2) - C (6 * a * b) * X + C (4 * a ^ 2) * X ^ 2]

/-- Numerators of the primitives in the (g_3) connection calculation. -/
def gaussManinPrimitiveB (a b : R) : Fin 2 → R[X] :=
  ![C (8 * a ^ 2) + C (72 * b) * X - C (48 * a) * X ^ 2,
    C (12 * a * b) + C (4 * a ^ 2) * X - C (72 * b) * X ^ 2]

/-- The numerator of (2d(S/y)) when written against (dx/y^3).
This keeps the computation valid over a general coefficient ring. -/
def gaussManinExactNumerator (f S : R[X]) : R[X] :=
  2 * S.derivative * f - S * f.derivative

/-- The two (g_2)-derivatives of the period frame reduce to its original
cohomology basis up to the exact differentials of the indicated (S/y).
The identity is cleared of (8(g_2^3-27g_3^2)) and the factor two in the
differentiation of (y^{-1}). -/
theorem gaussManinA_reduction (a b : R) (i : Fin 2) :
    let f := gaussManinCubic a b
    let G := gaussManinA a b
    let n : Fin 2 → R[X] := ![X, -(X ^ 2)]
    C (8 * gaussManinDiscriminant a b) * n i =
      2 * (C (G i 0) - C (G i 1) * X) * f +
        gaussManinExactNumerator f (gaussManinPrimitiveA a b i) := by
  fin_cases i <;>
    simp [gaussManinExactNumerator, gaussManinCubic, gaussManinA, gaussManinPrimitiveA,
      gaussManinDiscriminant, derivative_sub, derivative_add, derivative_mul, derivative_pow,
      map_ofNat, map_natCast] <;> ring

/-- The analogous exact reduction for the two (g_3)-derivatives. -/
theorem gaussManinB_reduction (a b : R) (i : Fin 2) :
    let f := gaussManinCubic a b
    let G := gaussManinB a b
    let n : Fin 2 → R[X] := ![1, -X]
    C (8 * gaussManinDiscriminant a b) * n i =
      2 * (C (G i 0) - C (G i 1) * X) * f +
        gaussManinExactNumerator f (gaussManinPrimitiveB a b i) := by
  fin_cases i <;>
    simp [gaussManinExactNumerator, gaussManinCubic, gaussManinB, gaussManinPrimitiveB,
      gaussManinDiscriminant, derivative_sub, derivative_add, derivative_mul, derivative_pow,
      map_ofNat, map_natCast] <;> ring

end Bertrand325
