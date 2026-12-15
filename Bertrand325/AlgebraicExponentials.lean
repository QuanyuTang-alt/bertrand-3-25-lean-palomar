module

public import Bertrand325.Nomes
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

/-- The logarithms of nonzero algebraic numbers form a rational vector space
inside ℂ, independently of any transcendence theorem. -/
def algebraicExponentialSpace : Submodule ℚ ℂ where
  carrier := {z | IsAlgebraic ℚ (Complex.exp z)}
  zero_mem' := by simp [isAlgebraic_one]
  add_mem' := by
    intro x y hx hy
    change IsAlgebraic ℚ (Complex.exp x) at hx
    change IsAlgebraic ℚ (Complex.exp y) at hy
    change IsAlgebraic ℚ (Complex.exp (x + y))
    rw [Complex.exp_add]
    exact hx.mul hy
  smul_mem' := by
    intro r z hz
    change IsAlgebraic ℚ (Complex.exp z) at hz
    change IsAlgebraic ℚ (Complex.exp (r • z))
    apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero r.den_nz)
    rw [← Complex.exp_nat_mul]
    have hr : (r.den : ℚ) * r = (r.num : ℚ) := by
      calc
        (r.den : ℚ) * r = r * r.den := mul_comm ..
        _ = _ := (eq_div_iff (by exact_mod_cast r.den_nz)).mp (Rat.num_div_den r).symm
    have hrC : (r.den : ℂ) * (r : ℂ) = (r.num : ℂ) := by exact_mod_cast hr
    rw [← Rat.cast_smul_eq_qsmul ℂ r z, smul_eq_mul,
      ← mul_assoc, hrC, Complex.exp_int_mul]
    apply mem_algebraicClosure_iff.mp
    exact zpow_mem (mem_algebraicClosure_iff.mpr hz : Complex.exp z ∈ algebraicClosure ℚ ℂ) _

/-- The exponential of every vector in the rational span of the original
logarithms is algebraic; in particular the claim does not require a basis
chosen as a subfamily of the original logarithms. -/
theorem algebraic_exp_of_mem_span {S : Set ℂ}
    (hS : ∀ z ∈ S, IsAlgebraic ℚ (Complex.exp z)) {z : ℂ}
    (hz : z ∈ Submodule.span ℚ S) : IsAlgebraic ℚ (Complex.exp z) :=
  (Submodule.span_le.mpr hS : Submodule.span ℚ S ≤ algebraicExponentialSpace) hz

end Bertrand325
