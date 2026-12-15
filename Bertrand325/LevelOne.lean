module

public import Bertrand325.ModularJ
public import Bertrand325.Polynomial
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial

/-- The level-one cyclic modular polynomial, with the convention `Y - X`. -/
def phiOne : QXY := Polynomial.X - Polynomial.C Polynomial.X

theorem phiOne_irreducible : Irreducible phiOne := by
  exact Polynomial.irreducible_X_sub_C (Polynomial.X : Polynomial ℚ)

/-- Any irreducible rational relation at a repeated transcendental value is a
scalar multiple of the level-one cyclic polynomial. -/
theorem scalar_phiOne_of_diagonal_zero {x : ℂ} (hx : Transcendental ℚ x)
    {p : QXY} (hp : Irreducible p) (hp0 : evalXY x x p = 0) :
    ∃ c : ℚ, c ≠ 0 ∧ p = Polynomial.C (Polynomial.C c) * phiOne := by
  apply scalar_of_common_zero hx hp phiOne_irreducible hp0
  simp [evalXY, phiOne]

end Bertrand325
