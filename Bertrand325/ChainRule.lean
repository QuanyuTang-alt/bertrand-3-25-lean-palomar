module

public import Bertrand325.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial
open scoped Topology

/-- Partial differentiation in the inner (first) polynomial variable. -/
def partialX (P : QXY) : QXY := P.sum fun n p => monomial n p.derivative

@[simp] theorem partialX_add (P Q : QXY) : partialX (P+Q) = partialX P + partialX Q := by
  unfold partialX
  rw [Polynomial.sum_add_index] <;> simp [map_add]

@[simp] theorem partialX_monomial (n : ℕ) (p : Polynomial ℚ) :
    partialX (monomial n p) = monomial n p.derivative := by
  simp [partialX, Polynomial.sum_monomial_index]

@[simp] theorem partialX_partialY (P : QXY) :
    partialX P.derivative = (partialX P).derivative := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n p =>
    simp [Polynomial.derivative_monomial, Polynomial.derivative_mul]

private theorem eval_monomial (x y : ℂ) (n : ℕ) (p : Polynomial ℚ) :
    evalXY x y (monomial n p) = aeval x p * y ^ n := by
  simp [evalXY, eval₂_monomial]

@[simp] theorem evalXY_add (x y : ℂ) (p q : QXY) :
    evalXY x y (p+q) = evalXY x y p + evalXY x y q := by
  simp [evalXY, eval₂_add]

/-- First-order chain rule for a rational bivariate polynomial. -/
theorem hasDerivAt_evalXY {f g : ℂ → ℂ} {a u v : ℂ}
    (hf : HasDerivAt f u a) (hg : HasDerivAt g v a) (P : QXY) :
    HasDerivAt (fun z => evalXY (f z) (g z) P)
      (evalXY (f a) (g a) (partialX P) * u + evalXY (f a) (g a) P.derivative * v) a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := HasDerivAt.add hp hq
    rw [show (fun z => evalXY (f z) (g z) (p + q)) =
        (fun z => evalXY (f z) (g z) p + evalXY (f z) (g z) q) by
          funext z; exact evalXY_add ..]
    simp only [partialX_add, map_add, evalXY_add]
    convert h using 1; ring
  | monomial n p =>
    have h := HasDerivAt.mul (HasDerivAt.comp a (p.hasDerivAt_aeval (f a)) hf) (HasDerivAt.pow hg n)
    simp only [partialX_monomial, derivative_monomial, eval_monomial, map_mul, map_natCast]
    convert h using 1
    · funext z; rfl
    · simp only [Pi.pow_apply, Function.comp_apply]; ring

/-- Differentiate an identity of two holomorphic branches once and twice.
The input is a functional identity near `a`, not a pair of jet equations. -/
theorem equations_of_local_identity {f g f₁ g₁ : ℂ → ℂ} {a u₂ v₂ : ℂ} (P : QXY)
    (hf : ∀ᶠ z in 𝓝 a, HasDerivAt f (f₁ z) z)
    (hg : ∀ᶠ z in 𝓝 a, HasDerivAt g (g₁ z) z)
    (hf₁ : HasDerivAt f₁ u₂ a) (hg₁ : HasDerivAt g₁ v₂ a)
    (hzero : (fun z => evalXY (f z) (g z) P) =ᶠ[𝓝 a] (fun _ => 0)) :
    let E := evalXY (f a) (g a)
    E (partialX P) * f₁ a + E P.derivative * g₁ a = 0 ∧
    E (partialX P) * u₂ + E P.derivative * v₂ + E (partialX (partialX P)) * (f₁ a)^2 +
      2 * E (partialX P.derivative) * f₁ a * g₁ a + E P.derivative.derivative * (g₁ a)^2 = 0 := by
  dsimp only
  have hfirst : ∀ᶠ z in 𝓝 a,
      evalXY (f z) (g z) (partialX P) * f₁ z + evalXY (f z) (g z) P.derivative * g₁ z = 0 := by
    filter_upwards [hf, hg, hzero.eventuallyEq_nhds] with z hzf hzg hz
    exact ((hasDerivAt_evalXY hzf hzg P).congr_of_eventuallyEq hz.symm).unique (hasDerivAt_const _ _)
  refine ⟨hfirst.self_of_nhds, ?_⟩
  have hx := hasDerivAt_evalXY hf.self_of_nhds hg.self_of_nhds (partialX P)
  have hy := hasDerivAt_evalXY hf.self_of_nhds hg.self_of_nhds P.derivative
  have hsecond := HasDerivAt.add (HasDerivAt.mul hx hf₁) (HasDerivAt.mul hy hg₁)
  have h : (fun z => evalXY (f z) (g z) (partialX P) * f₁ z +
      evalXY (f z) (g z) P.derivative * g₁ z) =ᶠ[𝓝 a] (fun _ => 0) := hfirst
  have hz := (hsecond.congr_of_eventuallyEq h.symm).unique (hasDerivAt_const _ _)
  rw [← partialX_partialY P] at hz
  linear_combination hz

end Bertrand325
