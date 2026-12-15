module

public import Bertrand325.Nomes
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic

@[expose] public noncomputable section

open scoped UpperHalfPlane

namespace Bertrand325

/-- The Tate period and the logarithms specified by the two lifts. -/
def logTuple (τ σ : ℍ) : Fin 3 → ℂ := ![theta, theta * (τ : ℂ), theta * (σ : ℂ)]

private theorem scale_rat (r : ℚ) (m : ℕ) :
    ((m * r.den : ℕ) : ℂ) * (r : ℂ) = (((m : ℤ) * r.num : ℤ) : ℂ) := by
  have h : (r.den : ℚ) * r = r.num := by
    have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    calc
      (r.den : ℚ) * r = r * r.den := mul_comm ..
      _ = _ := (eq_div_iff hd).mp (Rat.num_div_den r).symm
  have hc : (r.den : ℂ) * (r : ℂ) = (r.num : ℂ) := by exact_mod_cast h
  push_cast
  rw [mul_assoc, hc]

/-- Pairwise multiplicative independence supplies the exact rational linear
independence required for the three logarithms. -/
theorem logTuple_linearIndependent {τ σ : ℍ}
    (hi : ¬ MultiplicativelyDependent (nome τ) (nome σ)) :
    LinearIndependent ℚ (logTuple τ σ) := by
  apply Fintype.linearIndependent_iff.mpr
  intro v hv i
  let r := v 0
  let s := v 1
  let t := v 2
  have he : (r : ℂ) * theta + (s : ℂ) * (theta * (τ : ℂ)) +
      (t : ℂ) * (theta * (σ : ℂ)) = 0 := by
    simpa [Fin.sum_univ_succ, logTuple, r, s, t, Algebra.smul_def, add_assoc] using hv
  let D := r.den * s.den * t.den
  let a : ℤ := ((s.den * t.den : ℕ) : ℤ) * r.num
  let b : ℤ := ((r.den * t.den : ℕ) : ℤ) * s.num
  let c : ℤ := ((r.den * s.den : ℕ) : ℤ) * t.num
  have ea : (D : ℂ) * (r : ℂ) = (a : ℂ) := by
    simpa [D, a, mul_comm, mul_left_comm, mul_assoc] using scale_rat r (s.den * t.den)
  have eb : (D : ℂ) * (s : ℂ) = (b : ℂ) := by
    simpa [D, b, mul_comm, mul_left_comm, mul_assoc] using scale_rat s (r.den * t.den)
  have ec : (D : ℂ) * (t : ℂ) = (c : ℂ) := scale_rat t (r.den * s.den)
  have hI : (b : ℂ) * (τ : ℂ) + (c : ℂ) * (σ : ℂ) = (-a : ℤ) := by
    apply (mul_right_inj' theta_ne_zero).mp
    push_cast
    linear_combination (D : ℂ) * he - theta * ea - (theta * (τ : ℂ)) * eb -
      (theta * (σ : ℂ)) * ec
  have hb : b = 0 := by
    by_contra h
    exact hi ⟨b, c, Or.inl h, (nome_relation_iff τ σ b c).mpr ⟨-a, hI⟩⟩
  have hc : c = 0 := by
    by_contra h
    exact hi ⟨b, c, Or.inr h, (nome_relation_iff τ σ b c).mpr ⟨-a, hI⟩⟩
  have ha : a = 0 := by simpa [hb, hc] using hI
  have hD : (D : ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by simp [D])
  have hr : r = 0 := by
    have h : (r : ℂ) = 0 := (mul_eq_zero.mp (by simpa [ha] using ea)).resolve_left hD
    exact_mod_cast h
  have hs : s = 0 := by
    have h : (s : ℂ) = 0 := (mul_eq_zero.mp (by simpa [hb] using eb)).resolve_left hD
    exact_mod_cast h
  have ht : t = 0 := by
    have h : (t : ℂ) = 0 := (mul_eq_zero.mp (by simpa [hc] using ec)).resolve_left hD
    exact_mod_cast h
  fin_cases i
  · exact hr
  · exact hs
  · exact ht

end Bertrand325
