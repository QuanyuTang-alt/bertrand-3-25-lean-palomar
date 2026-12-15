module

public import Bertrand325.Primitive
public import Bertrand325.ModularJ
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325
open scoped UpperHalfPlane

/-- An integer translation leaves the nome and thus the normalized modular invariant unchanged. -/
theorem j_eq_of_int_translate {τ σ : ℍ} (k : ℤ) (hk : (σ : ℂ) = (τ : ℂ) + (k : ℂ)) :
    j σ = j τ := by
  apply j_eq_of_nome_eq
  rw [nome, nome, hk, mul_add, Complex.exp_add, mul_comm theta (k : ℂ)]
  simp [theta, Complex.exp_int_mul_two_pi_mul_I]

/-- Convert the primitive signed triangular representative to one whose middle
entry is in the standard nonnegative range. The output retains the exact
integer translation of the original second argument. -/
theorem normalized_coset_of_dependent {τ σ : ℍ}
    (h : MultiplicativelyDependent (nome τ) (nome σ)) :
    ∃ a b d : ℕ, ∃ k : ℤ, 0 < a ∧ b < d ∧ Nat.gcd a (Nat.gcd b d) = 1 ∧
      (σ : ℂ) = ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ) + k := by
  obtain ⟨A,B,D,hA,hD,hG,hrel⟩ := primitive_affine_of_dependent h
  have hB0 : 0 ≤ B % D := Int.emod_nonneg _ hD.ne'
  have hBD : B % D < D := Int.emod_lt_of_pos _ hD
  have ha : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hA.le
  have hb : ((B % D).toNat : ℤ) = B % D := Int.toNat_of_nonneg hB0
  have hd : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD.le
  have hg : Nat.gcd A.toNat (Nat.gcd (B % D).toNat D.toNat) = 1 := by
    rw [← Int.gcd_natCast_natCast (B % D).toNat D.toNat, hb, hd, Int.gcd_emod]
    rw [← Int.gcd_natCast_natCast A.toNat _, ha]
    simpa [Int.gcd_def, Nat.gcd_assoc] using hG
  refine ⟨A.toNat, (B % D).toNat, D.toNat, B / D, by omega, by omega, hg, ?_⟩
  have haC : (A.toNat : ℂ) = A := by exact_mod_cast ha
  have hbC : ((B % D).toNat : ℂ) = (((B % D : ℤ)) : ℂ) := by exact_mod_cast hb
  have hdC : (D.toNat : ℂ) = D := by exact_mod_cast hd
  have hd0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hh := congrArg (fun i : ℤ => (i : ℂ)) (Int.emod_add_mul_ediv B D)
  push_cast at hh
  rw [haC, hbC, hdC]
  apply (mul_left_inj' hd0).mp
  field_simp
  linear_combination hrel - hh

end Bertrand325
