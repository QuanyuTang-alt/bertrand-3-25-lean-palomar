module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic

@[expose] public noncomputable section

open Polynomial
open scoped Polynomial

namespace Bertrand325

variable (K : Type*) [CommRing K] [IsDomain K] [CharZero K]

/-- Right hand side of the monic short Weierstrass equation. -/
def shortCubic (A B : K) : K[X] := X ^ 3 + C A * X + C B

/-- The coefficient of `dx/(2y)` in `d(q(x)y)` for `y² = f(x)`. -/
def ellipticExactOdd (A B : K) : K[X] →ₗ[K] K[X] :=
  (LinearMap.mulLeft K (C 2 * shortCubic K A B)).comp derivative +
    LinearMap.mulLeft K (shortCubic K A B).derivative

omit [IsDomain K] [CharZero K] in
theorem ellipticExactOdd_apply (A B : K) (q : K[X]) :
    ellipticExactOdd K A B q = C 2 * shortCubic K A B * q.derivative +
      (shortCubic K A B).derivative * q := rfl

omit [IsDomain K] [CharZero K] in
theorem ellipticExactOdd_monomial (A B : K) (n : ℕ) (b : K) :
    ellipticExactOdd K A B (monomial n b) =
      monomial (n + 2) ((2 * (n : K) + 3) * b) +
      monomial n ((2 * (n : K) + 1) * A * b) +
      monomial (n - 1) (2 * (n : K) * B * b) := by
  rw [ellipticExactOdd_apply]
  simp only [shortCubic, derivative_add, derivative_mul, derivative_C, derivative_X,
    derivative_pow, zero_mul, zero_add, mul_one, add_zero, derivative_monomial]
  cases n with
  | zero =>
    norm_num
    rw [show (monomial 2 (3 * b) : K[X]) = C (3 * b) * X^2 by rw [C_mul_X_pow_eq_monomial]]
    simp only [map_mul, map_ofNat]
    ring
  | succ n =>
    simp only [Nat.succ_sub_one, ← C_mul_X_pow_eq_monomial]
    norm_num only [show (3 - 1 : ℕ) = 2 by decide, Nat.cast_ofNat]
    simp only [Nat.cast_succ, map_add, map_mul, map_one, map_ofNat]
    ring

/-- Polynomials of degree at most one meet the exact odd differentials trivially.
This is proved below through exact leading coefficients. -/
theorem ellipticExactOdd_leading (A B : K) {q : K[X]} (hq : q ≠ 0) :
    (ellipticExactOdd K A B q).natDegree = q.natDegree + 2 := by
  have hf : shortCubic K A B = C 1 * X ^ 3 + C 0 * X ^ 2 + C A * X + C B := by
    simp [shortCubic]
  have hfm : (shortCubic K A B).Monic := by
    rw [Monic, hf, leadingCoeff_cubic (one_ne_zero : (1 : K) ≠ 0)]
  have hfd : (shortCubic K A B).natDegree = 3 := by
    rw [hf, natDegree_cubic (one_ne_zero : (1 : K) ≠ 0)]
  let n := q.natDegree
  let f := shortCubic K A B
  have hfc : f.leadingCoeff = 1 := hfm.leadingCoeff
  have hfd' : f.natDegree = 3 := hfd
  have hQ : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  rw [ellipticExactOdd_apply]
  change (C 2 * f * q.derivative + f.derivative * q).natDegree = n + 2
  let p : K[X] := C 2 * f * q.derivative
  let s : K[X] := f.derivative * q
  have hs : s.natDegree = n + 2 := by
    dsimp only [s]
    rw [natDegree_mul (derivative_ne_zero.mpr (by simp [hfd'])) hq,
      natDegree_derivative, hfd']
    omega
  have hcs : s.coeff (n + 2) = 3 * q.leadingCoeff := by
    rw [← hs, coeff_natDegree]
    change (f.derivative * q).leadingCoeff = _
    rw [leadingCoeff_mul, leadingCoeff_derivative, hfc, hfd']
    norm_num
  have hp : p.natDegree ≤ n + 2 := by
    by_cases hn : n = 0
    · have hq' : q.derivative = 0 := derivative_eq_zero.mpr hn
      simp [p, hq']
    · dsimp only [p]
      have h : (C 2 * f * q.derivative).natDegree ≤ (C (2 : K)).natDegree + f.natDegree + q.derivative.natDegree :=
        (natDegree_mul_le (p := C 2 * f) (q := q.derivative)).trans
          (Nat.add_le_add_right (natDegree_mul_le (p := C 2) (q := f)) q.derivative.natDegree)
      simp only [natDegree_C, hfd', zero_add, natDegree_derivative] at h
      change _ ≤ 3 + (n - 1) at h
      exact h.trans (by omega)
  have hcp : p.coeff (n + 2) = 2 * (n : K) * q.leadingCoeff := by
    by_cases hn : n = 0
    · simp [p, hn, derivative_eq_zero.mpr hn]
    · have he : p.natDegree = n + 2 := by
        dsimp only [p]
        have h2 : (C 2 : K[X]) ≠ 0 := by simp
        rw [natDegree_mul (mul_ne_zero h2 hfm.ne_zero) (derivative_ne_zero.mpr hn),
          natDegree_mul h2 hfm.ne_zero, natDegree_C, zero_add, hfd', natDegree_derivative]
        change 3 + (n - 1) = n + 2
        omega
      rw [← he, coeff_natDegree]
      change (C 2 * f * q.derivative).leadingCoeff = _
      simp only [leadingCoeff_mul, leadingCoeff_C, hfc, mul_one, leadingCoeff_derivative]
      ring
  change (p + s).natDegree = n + 2
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_add_le_of_degree_le hp hs.le)
  rw [coeff_add, hcp, hcs, ← add_mul]
  have hc : (2 : K) * (n : K) + 3 ≠ 0 := by exact_mod_cast (show 2 * n + 3 ≠ 0 by omega)
  exact mul_ne_zero hc hQ

/-- The exact-form operator is injective, with no discriminant or independence
hypothesis: its nonzero input always raises the polynomial degree by two. -/
theorem ellipticExactOdd_injective (A B : K) :
    Function.Injective (ellipticExactOdd K A B) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  rw [LinearMap.mem_ker] at hq
  by_contra h
  have hd := ellipticExactOdd_leading K A B h
  rw [hq, natDegree_zero] at hd
  omega

variable [Algebra ℚ K]

/-- Every odd form has a degree-at-most-one representative modulo an exact form.
This is the algebraic polynomial reduction step for the elliptic de Rham calculation,
not yet an identification with geometric cohomology. -/
theorem ellipticOdd_normalForm (A B : K) (p : K[X]) :
    ∃ q r : K[X], p = ellipticExactOdd K A B q + r ∧ r.natDegree ≤ 1 := by
  classical
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : n ≤ 1
    · exact ⟨0, p, by simp, h ▸ hn⟩
    · have hn2 : 2 ≤ n := by omega
      have hn0 : n ≠ 0 := by omega
      have hp : p ≠ 0 := by intro hp; rw [hp, natDegree_zero] at h; omega
      let m := n - 2
      let d : ℚ := 2 * (m : ℚ) + 3
      let c : K := (algebraMap ℚ K d⁻¹) * p.leadingCoeff
      let q : K[X] := monomial m c
      have hden : d ≠ 0 := by
        dsimp [d]
        exact_mod_cast (show 2 * m + 3 ≠ 0 by omega)
      have hc : c ≠ 0 :=
        mul_ne_zero ((_root_.map_ne_zero (algebraMap ℚ K)).2 (inv_ne_zero hden))
          (leadingCoeff_ne_zero.mpr hp)
      have hq : q ≠ 0 := by simpa only [q, ne_eq, monomial_eq_zero_iff] using hc
      have hqd : q.natDegree = m := by rw [natDegree_monomial]; simp [hc]
      have hEd : (ellipticExactOdd K A B q).natDegree = n := by
        rw [ellipticExactOdd_leading K A B hq, hqd]
        dsimp only [m]
        omega
      have hE : (ellipticExactOdd K A B q).leadingCoeff = p.leadingCoeff := by
        rw [leadingCoeff, hEd]
        dsimp only [q]
        rw [ellipticExactOdd_monomial]
        have hnm : n = m + 2 := by dsimp only [m]; omega
        rw [hnm]
        simp only [coeff_add, coeff_monomial]
        simp only [show m ≠ m + 2 by omega, show m - 1 ≠ m + 2 by omega,
          ↓reduceIte, add_zero]
        have hcast : (2 * (m : K) + 3) = algebraMap ℚ K d := by
          simp only [d, map_add, map_mul, map_natCast, map_ofNat]
        rw [hcast]
        change algebraMap ℚ K d * (algebraMap ℚ K d⁻¹ * p.leadingCoeff) = p.leadingCoeff
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hden, map_one, one_mul]
      let r := p - ellipticExactOdd K A B q
      have hdr : r.natDegree < n := by
        have he : p.degree = (ellipticExactOdd K A B q).degree := by
          rw [degree_eq_natDegree hp, degree_eq_natDegree (by
            intro hh
            rw [hh, natDegree_zero] at hEd
            omega), h, hEd]
        have hh := degree_sub_lt_left he hp hE.symm
        by_cases hr : r = 0
        · simp [hr]; omega
        · exact h ▸ (natDegree_lt_natDegree_iff hr).mpr hh
      obtain ⟨q', r', he, hr'⟩ := ih r.natDegree hdr r rfl
      refine ⟨q + q', r', ?_, hr'⟩
      rw [map_add]
      dsimp only [r] at he
      linear_combination he

/-- The degree-one normal representative is unique, since exact forms have degree
at least two unless they are zero. -/
theorem ellipticOdd_normalForm_unique (A B : K) {q q' r r' : K[X]}
    (hr : r.natDegree ≤ 1) (hr' : r'.natDegree ≤ 1)
    (h : ellipticExactOdd K A B q + r = ellipticExactOdd K A B q' + r') :
    q = q' ∧ r = r' := by
  have he : ellipticExactOdd K A B (q - q') = r' - r := by
    rw [map_sub]
    linear_combination h
  have hqq : q - q' = 0 := by
    by_contra hh
    have hd := ellipticExactOdd_leading K A B hh
    have hb : (r' - r).natDegree ≤ 1 := natDegree_sub_le_of_le hr' hr
    rw [he] at hd
    omega
  have hq := sub_eq_zero.mp hqq
  refine ⟨hq, ?_⟩
  rw [hq] at h
  exact add_left_cancel h

/-- The polynomial odd-form quotient in the short cubic model. -/
abbrev EllipticOddQuotient (A B : K) := K[X] ⧸ LinearMap.range (ellipticExactOdd K A B)

/-- The candidate basis forms are `dx/(2y)` and `x dx/(2y)`. Their coefficients
are encoded by this actual map into the quotient by polynomial exact forms. -/
def ellipticOddBasisMap (A B : K) : (K × K) →ₗ[K] EllipticOddQuotient K A B :=
  (LinearMap.range (ellipticExactOdd K A B)).mkQ.comp
    (((Algebra.linearMap K K[X]).comp (LinearMap.fst K K K)) +
      (LinearMap.mulLeft K X).comp ((Algebra.linearMap K K[X]).comp (LinearMap.snd K K K)))

/-- The two low-degree forms form a basis of the polynomial odd-form quotient. -/
theorem ellipticOddBasisMap_bijective (A B : K) :
    Function.Bijective (ellipticOddBasisMap K A B) := by
  have hlow (a b : K) : (C a + X * C b : K[X]).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le (by simp)
    exact (natDegree_mul_le (p := X) (q := C b)).trans (by simp)
  constructor
  · intro u v h
    have he : (C u.1 + X * C u.2 - (C v.1 + X * C v.2)) ∈
        LinearMap.range (ellipticExactOdd K A B) := by
      change Submodule.Quotient.mk (C u.1 + X * C u.2) =
        (Submodule.Quotient.mk (C v.1 + X * C v.2) : EllipticOddQuotient K A B) at h
      exact (Submodule.Quotient.eq _).mp h
    obtain ⟨q, hq⟩ := he
    have hh : ellipticExactOdd K A B q + (C v.1 + X * C v.2) =
        ellipticExactOdd K A B 0 + (C u.1 + X * C u.2) := by rw [hq, map_zero]; abel
    have hpoly := (ellipticOdd_normalForm_unique K A B (hlow v.1 v.2) (hlow u.1 u.2) hh).2
    apply Prod.ext
    · have h₀ := congrArg (fun p : K[X] ↦ p.coeff 0) hpoly
      simpa using h₀.symm
    · have h₁ := congrArg (fun p : K[X] ↦ p.coeff 1) hpoly
      simpa using h₁.symm
  · intro x
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (ellipticExactOdd K A B)) x
    obtain ⟨q, r, he, hr⟩ := ellipticOdd_normalForm K A B p
    refine ⟨(r.coeff 0, r.coeff 1), ?_⟩
    have hrform : r = C (r.coeff 0) + X * C (r.coeff 1) := by
      apply Polynomial.ext
      intro n
      by_cases h0 : n = 0
      · subst n; simp
      · by_cases h1 : n = 1
        · subst n; simp
        · rw [coeff_eq_zero_of_natDegree_lt (hr.trans_lt (by omega))]
          have hX : (X : K[X]).coeff n = 0 := by
            rw [← monomial_one_one_eq_X, coeff_monomial]
            simp [Ne.symm h1]
          simp [coeff_add, coeff_C, h0, hX]
    change Submodule.Quotient.mk (C (r.coeff 0) + X * C (r.coeff 1)) =
      (Submodule.Quotient.mk p : EllipticOddQuotient K A B)
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨-q, ?_⟩
    rw [map_neg, he, ← hrform]
    abel

/-- The polynomial odd-form quotient is genuinely two-dimensional. No statement
about the geometric cohomology or quasi-periods is hidden in this construction. -/
def ellipticOddBasisEquiv (A B : K) : (K × K) ≃ₗ[K] EllipticOddQuotient K A B :=
  LinearEquiv.ofBijective (ellipticOddBasisMap K A B) (ellipticOddBasisMap_bijective K A B)

/-- Every polynomial has a polynomial antiderivative in characteristic zero.
This is the even-form elimination used after writing a regular function in the
basis `1,y` over the polynomial ring in `x`. -/
theorem polynomial_exists_primitive (p : K[X]) : ∃ q : K[X], q.derivative = p := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p'+q', by rw [derivative_add, hp', hq']⟩
  | monomial n c =>
    let d : ℚ := n + 1
    refine ⟨monomial (n + 1) (c * algebraMap ℚ K d⁻¹), ?_⟩
    rw [derivative_monomial_succ]
    congr 1
    have hcast : ((n : K) + 1) = algebraMap ℚ K d := by simp [d]
    rw [hcast, mul_assoc, ← map_mul, inv_mul_cancel₀, map_one, mul_one]
    dsimp [d]
    positivity

end Bertrand325
