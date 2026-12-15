module

public import Bertrand325.EllipticTorusPoint
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

/-- Negation in the actual Weierstrass group agrees with negation of the
marked lattice parameter. -/
theorem nomeEllipticPoint_neg (τ : UpperHalfPlane) (z : ℂ) :
    nomeEllipticPoint τ (-z) = -nomeEllipticPoint τ z := by
  let P := nomePeriodPair τ
  by_cases h : z ∈ P.lattice
  · have hn : -z ∈ P.lattice := neg_mem h
    simp only [nomeEllipticPoint, show z ∈ (nomePeriodPair τ).lattice from h,
      show -z ∈ (nomePeriodPair τ).lattice from hn, dite_true]
    change (0 : (periodCubic P).toAffine.Point) = -0
    rw [neg_zero]
  · have hn : -z ∉ P.lattice := fun hneg => h (by simpa using neg_mem hneg)
    simp only [nomeEllipticPoint, show z ∉ (nomePeriodPair τ).lattice from h,
      show -z ∉ (nomePeriodPair τ).lattice from hn, dite_false,
      WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
      PeriodPair.weierstrassP_neg, PeriodPair.derivWeierstrassP_neg]
    simp [WeierstrassCurve.Affine.negY, periodCubic, neg_div]

/-- The marked analytic half-periods identify exactly the two-torsion
of the actual Weierstrass group. -/
theorem nomeEllipticPoint_twoTorsion_iff (τ : UpperHalfPlane) (z : ℂ) :
    2 • nomeEllipticPoint τ z = 0 ↔ 2 * z ∈ (nomePeriodPair τ).lattice := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, ← nomeEllipticPoint_neg, nomeEllipticPoint_eq_iff]
  rw [sub_eq_add_neg, ← neg_add, neg_mem_iff, two_mul]

end Bertrand325
