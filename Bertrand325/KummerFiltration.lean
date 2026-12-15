module

public import Bertrand325.AlgebraicExponentials
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

/-- The first row of the logarithmic comparison matrix in its path basis.
The Hodge subspace in this basis is the kernel of this linear form. -/
def kummerPeriodRow {r : ℕ} (L : Fin r → ℂ) : (Option (Fin r) → ℂ) →ₗ[ℂ] ℂ where
  toFun a := a none * theta + ∑ i, a (some i) * L i
  map_add' a b := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' s a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc, RingHom.id_apply]

/-- Rational vectors in the explicit Kummer Hodge subspace vanish when the
Tate period and the Kummer logarithms are linearly independent over ℚ. -/
theorem eq_zero_of_kummer_rational_hodge_vector {r : ℕ} (L : Fin r → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L))
    (a : Option (Fin r) → ℚ)
    (ha : (fun i => (a i : ℂ)) ∈ (kummerPeriodRow L).ker) : a = 0 := by
  rw [LinearMap.mem_ker] at ha
  change (a none : ℂ) * theta + ∑ i, (a (some i) : ℂ) * L i = 0 at ha
  apply funext
  intro i
  apply Fintype.linearIndependent_iff.mp hL a _ i
  rw [Fintype.sum_option]
  simpa only [Option.elim'_none, Option.elim'_some, ← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul] using ha

/-- A nonzero rational vector of quotient coordinates has no rational Hodge
lift in the explicit Kummer period matrix. This is the linear-algebra part
of the nonsplitting argument, not a computation of the Tannakian group. -/
theorem no_kummer_rational_hodge_lift {r : ℕ} (L : Fin r → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L))
    (β : Fin r → ℚ) (hβ : β ≠ 0) :
    ¬ ∃ c : ℚ, (c : ℂ) * theta + ∑ i, (β i : ℂ) * L i = 0 := by
  rintro ⟨c, h⟩
  let a := Option.elim' c β
  have ha : (fun i => (a i : ℂ)) ∈ (kummerPeriodRow L).ker := by
    rw [LinearMap.mem_ker]
    exact h
  apply hβ
  funext i
  exact congrFun (eq_zero_of_kummer_rational_hodge_vector L hL a ha) (some i)

/-- Every independent logarithmic basis vector exponentiates to an endpoint
other than one, so that the corresponding Kummer suspension is nonsingular. -/
theorem kummer_endpoint_ne_one {r : ℕ} (L : Fin r → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L)) (i : Fin r) : Complex.exp (L i) ≠ 1 := by
  classical
  intro hi
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hi
  let a : Option (Fin r) → ℚ := Option.elim' (-(n : ℚ)) (Pi.single i 1)
  have ha : (fun j => (a j : ℂ)) ∈ (kummerPeriodRow L).ker := by
    rw [LinearMap.mem_ker]
    simp only [kummerPeriodRow, LinearMap.coe_mk, AddHom.coe_mk, a,
      Option.elim'_none, Option.elim'_some]
    simp only [Pi.single_apply, apply_ite, Rat.cast_one, Rat.cast_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Rat.cast_neg, Rat.cast_intCast]
    rw [hn]
    unfold theta
    ring
  have hz := congrFun (eq_zero_of_kummer_rational_hodge_vector L hL a ha) (some i)
  simp [a] at hz

end Bertrand325
