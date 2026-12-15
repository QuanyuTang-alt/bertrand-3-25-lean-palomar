module

public import Bertrand325.EllipticSmooth
public import Bertrand325.KummerFiniteEtale
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial

variable {R : Type*} [CommRing R]

/-- The cubic whose roots give the nonzero two-torsion coordinates. -/
def ellipticTorsionCubic (a b : R) : R[X] := X ^ 3 + C a * X + C b

private theorem monic_quadratic_term {a b : R} {n : ℕ} (hn : 1 < n) :
    (X ^ n + C a * X + C b).Monic := by
  rw [add_assoc]
  apply monic_X_pow_add
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · refine (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le degree_X_le).trans_lt ?_)
    simpa using hn
  · exact degree_C_le.trans_lt (by exact_mod_cast (zero_lt_one.trans hn))

private theorem ellipticTorsionCubic_separable {a b : R}
    (h : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) : (ellipticTorsionCubic a b).Separable := by
  let d := (↑h.unit⁻¹ : R)
  have hd : d * (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    rw [← h.unit_spec]
    exact h.unit.inv_mul
  apply (separable_def' _).mpr
  let A : R[X] := C (27 * b) - C (18 * a) * X
  let B : R[X] := C (6 * a) * X ^ 2 - C (9 * b) * X + C (4 * a ^ 2)
  refine ⟨C d * A, C d * B, ?_⟩
  have he : A * ellipticTorsionCubic a b + B * (ellipticTorsionCubic a b).derivative =
      C (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [ellipticTorsionCubic, A, B, derivative_add, derivative_mul, derivative_pow,
      derivative_X, derivative_C, zero_mul, mul_one, zero_add, add_zero,
      map_add, map_mul, map_pow, map_ofNat, map_natCast]
    ring
  rw [mul_assoc, mul_assoc, ← mul_add, he, ← map_mul, hd, map_one]

/-- The ordered-root construction starts by adjoining one root. -/
abbrev EllipticFirstRoot (a b : R) := AdjoinRoot (ellipticTorsionCubic a b)

/-- After the first root is adjoined, this is the residual quadratic. -/
def ellipticTorsionQuadratic (a b : R) : (EllipticFirstRoot a b)[X] :=
  let e := AdjoinRoot.root (ellipticTorsionCubic a b)
  X ^ 2 + C e * X + C (e ^ 2 + algebraMap R _ a)

private theorem ellipticResidualDiscriminant_unit {a b : R}
    (h : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    let e := AdjoinRoot.root (ellipticTorsionCubic a b)
    IsUnit (e ^ 2 - 4 * (e ^ 2 + algebraMap R _ a)) := by
  let A : EllipticFirstRoot a b := algebraMap R _ a
  let B : EllipticFirstRoot a b := algebraMap R _ b
  let e := AdjoinRoot.root (ellipticTorsionCubic a b)
  have he : e ^ 3 + A * e + B = 0 := by
    have heval : aeval e (ellipticTorsionCubic a b) = 0 := by
      rw [show e = AdjoinRoot.root (ellipticTorsionCubic a b) from rfl,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    change eval₂ (algebraMap R (EllipticFirstRoot a b)) e (X ^ 3 + C a * X + C b) = 0 at heval
    simpa only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, A, B] using heval
  have hB : B = -(e ^ 3 + A * e) := by
    linear_combination he
  have hmul : (3 * e ^ 2 + A) ^ 2 * (e ^ 2 - 4 * (e ^ 2 + A)) =
      -(4 * A ^ 3 + 27 * B ^ 2) := by
    rw [hB]
    ring
  have h' : IsUnit (4 * A ^ 3 + 27 * B ^ 2) := by
    simpa only [A, B, map_add, map_mul, map_pow, map_ofNat] using
      h.map (algebraMap R (EllipticFirstRoot a b))
  exact ((Commute.all _ _).isUnit_mul_iff.mp (hmul.symm ▸ h'.neg)).2

private theorem ellipticTorsionQuadratic_separable {a b : R}
    (h : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) : (ellipticTorsionQuadratic a b).Separable := by
  let A := EllipticFirstRoot a b
  let e := AdjoinRoot.root (ellipticTorsionCubic a b)
  let c : A := e ^ 2 + algebraMap R A a
  let q := ellipticTorsionQuadratic a b
  have hq : q = X ^ 2 + C e * X + C c := rfl
  have hu : IsUnit (e ^ 2 - 4 * c) := ellipticResidualDiscriminant_unit h
  let d := (↑hu.unit⁻¹ : A)
  have hd : d * (e ^ 2 - 4 * c) = 1 := by
    rw [← hu.unit_spec]
    exact hu.unit.inv_mul
  have he : (-4 : A[X]) * q + (2 * X + C e) * q.derivative = C (e ^ 2 - 4 * c) := by
    rw [hq]
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C,
      zero_mul, mul_one, zero_add, add_zero, map_sub, map_pow, map_mul, map_ofNat, map_natCast]
    ring
  refine (separable_def' q).mpr ⟨C d * (-4), C d * (2 * X + C e), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, he, ← map_mul, hd, map_one]

/-- The algebra of an ordered splitting of the elliptic cubic. -/
abbrev EllipticOrderedRoots (a b : R) := AdjoinRoot (ellipticTorsionQuadratic a b)

theorem ellipticOrderedRoots_finiteEtale {a b : R}
    (h : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    Module.Finite R (EllipticOrderedRoots a b) ∧
      Algebra.Etale R (EllipticOrderedRoots a b) := by
  obtain ⟨h₁, h₂⟩ := adjoinRoot_finiteEtale
    (show (ellipticTorsionCubic a b).Monic from monic_quadratic_term (by decide))
    (ellipticTorsionCubic_separable h)
  obtain ⟨h₃, h₄⟩ := adjoinRoot_finiteEtale
    (show (ellipticTorsionQuadratic a b).Monic from monic_quadratic_term (by decide))
    (ellipticTorsionQuadratic_separable h)
  letI := h₁
  letI := h₂
  letI := h₃
  letI := h₄
  exact ⟨Module.Finite.trans (EllipticFirstRoot a b) _, Algebra.Etale.comp R (EllipticFirstRoot a b) _⟩

end Bertrand325
