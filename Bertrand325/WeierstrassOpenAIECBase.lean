module

public import Bertrand325.WeierstrassChartCore
public import OAI.NumberTheory.Transcendence.Modularity.EC.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Modularity
open MvPolynomial
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

/-- The actual elliptic curve object used by the marking and comparison library. -/
def weierstrassShortEC (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) : EC R := by
  let W : WeierstrassCurve R := ⟨0, 0, 0, a, b⟩
  refine @EC.mk R _ W ⟨?_⟩
  have hΔ : W.Δ = -((2 : R) ^ 4) * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact (h2.pow 4).neg.mul hD

theorem weierstrassShortEC_homogeneousEquation (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    (weierstrassShortEC a b h2 hD).toProjective.polynomial = weierstrassHomogeneousEquation a b := by
  simp only [weierstrassShortEC, WeierstrassCurve.toProjective,
    WeierstrassCurve.Projective.polynomial, weierstrassHomogeneousEquation, map_zero, zero_mul,
    mul_zero, add_zero, zero_add]
  ring

end Bertrand325
