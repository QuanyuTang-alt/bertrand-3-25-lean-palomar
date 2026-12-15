module

public import Bertrand325.EllipticSmooth
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Bertrand325.EllipticFormReduction
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325
open MvPolynomial

variable (R : Type*) [CommRing R] (a b : R)

/-- The tangent derivation to `y² = x³+ax+b`, specified on the actual polynomial
coordinates by `dx=2y` and `dy=3x²+a`. -/
def ellipticPolynomialDerivation (_b : R) : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) :=
  mkDerivation R ![C 2 * X 1, C 3 * X 0 ^ 2 + C a]

theorem ellipticPolynomialDerivation_equation :
    ellipticPolynomialDerivation R a b (ellipticAffineEquation a b) = 0 := by
  simp only [ellipticAffineEquation, map_sub, map_add, Derivation.leibniz_pow,
    Derivation.leibniz, derivation_C, ellipticPolynomialDerivation, mkDerivation_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, nsmul_eq_mul]
  norm_num [map_ofNat]
  ring

/-- The vector field preserves the actual defining ideal, so it descends to the
coordinate ring rather than requiring a tangent condition as an extra assumption. -/
theorem ellipticPolynomialDerivation_preserves (p : MvPolynomial (Fin 2) R)
    (hp : p ∈ Ideal.span {ellipticAffineEquation a b}) :
    ellipticPolynomialDerivation R a b p ∈ Ideal.span {ellipticAffineEquation a b} := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [Derivation.leibniz, ellipticPolynomialDerivation_equation, smul_zero, add_zero]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- The descended tangent derivation on the real affine coordinate ring. -/
def ellipticAffineDerivation : Derivation R (EllipticAffineRing a b) (EllipticAffineRing a b) :=
  Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective R _) (d := ellipticPolynomialDerivation R a b)
    (fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (ellipticPolynomialDerivation_preserves R a b p (Ideal.Quotient.eq_zero_iff_mem.mp hp)))

@[simp] theorem ellipticAffineDerivation_mk (p : MvPolynomial (Fin 2) R) :
    ellipticAffineDerivation R a b (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (ellipticPolynomialDerivation R a b p) := by
  unfold ellipticAffineDerivation
  exact Derivation.liftOfSurjective_apply _ _ p

/-- Actual affine x-coordinate. -/
def ellipticX : EllipticAffineRing a b := Ideal.Quotient.mk _ (X 0)

/-- Actual affine y-coordinate. -/
def ellipticY : EllipticAffineRing a b := Ideal.Quotient.mk _ (X 1)

@[simp] theorem ellipticAffineDerivation_X :
    ellipticAffineDerivation R a b (ellipticX R a b) = 2 * ellipticY R a b := by
  rw [ellipticX, ellipticAffineDerivation_mk]
  simp only [ellipticPolynomialDerivation, mkDerivation_X, Matrix.cons_val_zero,
    map_mul, ellipticY]
  rw [show (C 2 : MvPolynomial (Fin 2) R) = 2 by exact map_ofNat C 2, map_ofNat]

@[simp] theorem ellipticAffineDerivation_Y :
    ellipticAffineDerivation R a b (ellipticY R a b) =
      3 * ellipticX R a b ^ 2 + algebraMap R (EllipticAffineRing a b) a := by
  rw [ellipticY, ellipticAffineDerivation_mk]
  simp only [ellipticPolynomialDerivation, mkDerivation_X, Matrix.cons_val_one, Matrix.cons_val_zero,
    map_add, map_mul, map_pow, ellipticX]
  rw [show (C 3 : MvPolynomial (Fin 2) R) = 3 by exact map_ofNat C 3, map_ofNat]
  rfl

/-- The tangent functional on the actual module of Kähler differentials. -/
def ellipticFormCoord : Ω[EllipticAffineRing a b⁄R] →ₗ[EllipticAffineRing a b] EllipticAffineRing a b :=
  (ellipticAffineDerivation R a b).liftKaehlerDifferential

@[simp] theorem ellipticFormCoord_D (f : EllipticAffineRing a b) :
    ellipticFormCoord R a b (KaehlerDifferential.D R (EllipticAffineRing a b) f) =
      ellipticAffineDerivation R a b f :=
  (ellipticAffineDerivation R a b).liftKaehlerDifferential_comp_D f

/-- The cubic equation holds on the actual affine coordinate ring. -/
theorem ellipticXY_equation :
    ellipticY R a b ^ 2 = ellipticX R a b ^ 3 +
      algebraMap R (EllipticAffineRing a b) a * ellipticX R a b +
      algebraMap R (EllipticAffineRing a b) b := by
  have h : Ideal.Quotient.mk (Ideal.span {ellipticAffineEquation a b})
      (ellipticAffineEquation a b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply sub_eq_zero.mp
  change _ = 0 at h
  rw [show ellipticAffineEquation a b = X 1^2 - (X 0^3 + C a * X 0 + C b) by rfl,
    map_sub, map_pow, map_add, map_add, map_pow, map_mul] at h
  exact h

section FormGenerator

variable (h2 : IsUnit (2 : R)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2))

/-- A regular algebraic differential on the whole affine curve, including the
branch points `y=0`. The Bézout combination avoids division by `y`. -/
def ellipticRegularForm : Ω[EllipticAffineRing a b⁄R] :=
  let S := EllipticAffineRing a b
  let x := ellipticX R a b
  let y := ellipticY R a b
  let A := algebraMap R S a
  let B := algebraMap R S b
  let c := (↑((hD.map (algebraMap R S)).unit⁻¹) : S)
  let t := (↑((h2.map (algebraMap R S)).unit⁻¹) : S)
  (c * t * (27 * B - 18 * A * x) * y) • KaehlerDifferential.D R S x +
    (c * (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2)) • KaehlerDifferential.D R S y

/-- The regular form evaluates to one under the actual descended tangent derivation. -/
theorem ellipticFormCoord_regular :
    ellipticFormCoord R a b (ellipticRegularForm R a b h2 hD) = 1 := by
  let S := EllipticAffineRing a b
  let x := ellipticX R a b
  let y := ellipticY R a b
  let A := algebraMap R S a
  let B := algebraMap R S b
  let c := (↑((hD.map (algebraMap R S)).unit⁻¹) : S)
  let t := (↑((h2.map (algebraMap R S)).unit⁻¹) : S)
  have hc : c * (4 * A^3 + 27 * B^2) = 1 := by
    have h : ((hD.map (algebraMap R S)).unit : S) = 4 * A^3 + 27 * B^2 := by
      rw [IsUnit.unit_spec, map_add, map_mul, map_pow, map_mul, map_pow, map_ofNat, map_ofNat]
    rw [← h]
    exact Units.inv_mul _
  have ht : t * 2 = 1 := by
    have h : ((h2.map (algebraMap R S)).unit : S) = 2 := by rw [IsUnit.unit_spec, map_ofNat]
    rw [← h]
    exact Units.inv_mul _
  have he := ellipticXY_equation R a b
  change y^2 = x^3 + A*x + B at he
  rw [ellipticRegularForm, map_add, map_smul, map_smul, ellipticFormCoord_D, ellipticFormCoord_D,
    ellipticAffineDerivation_X, ellipticAffineDerivation_Y]
  change (c * t * (27 * B - 18 * A * x) * y) * (2 * y) +
    (c * (6 * A * x^2 - 9 * B * x + 4 * A^2)) * (3*x^2 + A) = 1
  calc
    _ = c * ((27*B - 18*A*x) * y^2 + (6*A*x^2 - 9*B*x + 4*A^2) * (3*x^2+A)) +
      c * (t*2 - 1) * (27*B-18*A*x) * y^2 := by ring
    _ = 1 := by rw [ht, he, shortCubic_bezout, hc]; ring

theorem elliptic_DX_regular :
    KaehlerDifferential.D R (EllipticAffineRing a b) (ellipticX R a b) =
      (2 * ellipticY R a b) • ellipticRegularForm R a b h2 hD := by
  let S := EllipticAffineRing a b
  let x := ellipticX R a b
  let y := ellipticY R a b
  let A := algebraMap R S a
  let B := algebraMap R S b
  let D := KaehlerDifferential.D R S
  let c := (↑((hD.map (algebraMap R S)).unit⁻¹) : S)
  let t := (↑((h2.map (algebraMap R S)).unit⁻¹) : S)
  let U := 27 * B - 18 * A * x
  let V := 6 * A * x^2 - 9 * B * x + 4 * A^2
  have hc : c * (4*A^3 + 27*B^2) = 1 := by
    have h : ((hD.map (algebraMap R S)).unit : S) = 4*A^3 + 27*B^2 := by
      rw [IsUnit.unit_spec, map_add, map_mul, map_pow, map_mul, map_pow, map_ofNat, map_ofNat]
    rw [← h]; exact Units.inv_mul _
  have ht : t * 2 = 1 := by
    have h : ((h2.map (algebraMap R S)).unit : S) = 2 := by rw [IsUnit.unit_spec, map_ofNat]
    rw [← h]; exact Units.inv_mul _
  have he := ellipticXY_equation R a b
  change y^2 = x^3 + A*x + B at he
  have hRel : (2*y) • D y = (3*x^2+A) • D x := by
    have hh := congrArg D he
    have hA : D A = 0 := D.map_algebraMap a
    have hB : D B = 0 := D.map_algebraMap b
    simp only [map_add, Derivation.leibniz_pow, Derivation.leibniz, hA, hB, smul_zero, add_zero,
      ← Nat.cast_smul_eq_nsmul S] at hh
    simpa only [show (2-1 : ℕ)=1 by decide, show (3-1 : ℕ)=2 by decide, pow_one,
      Nat.cast_ofNat, smul_smul, ← add_smul] using hh
  change D x = (2*y) • ((c*t*U*y) • D x + (c*V) • D y)
  have hsum : (2*y) • ((c*t*U*y) • D x + (c*V) • D y) =
      (2*y*(c*t*U*y)) • D x + (2*y*(c*V)) • D y := by module
  rw [hsum]
  have hterm : (2*y*(c*V)) • D y = (c*V*(3*x^2+A)) • D x := by
    have hh := congrArg (fun ω : Ω[S⁄R] ↦ (c*V) • ω) hRel
    convert hh using 1 <;> module
  rw [hterm]
  have hcombine : (2*y*(c*t*U*y)) • D x + (c*V*(3*x^2+A)) • D x =
      (2*y*(c*t*U*y)+c*V*(3*x^2+A)) • D x := by module
  rw [hcombine]
  have hcoeff : 2*y*(c*t*U*y)+c*V*(3*x^2+A)=1 := by
    calc
      _ = c*(U*y^2+V*(3*x^2+A))+c*(t*2-1)*U*y^2 := by ring
      _ = 1 := by rw [ht, he]; rw [show U * (x^3+A*x+B) + V * (3*x^2+A) = 4*A^3+27*B^2 from shortCubic_bezout A B x, hc]; ring
  rw [hcoeff]
  module

theorem elliptic_DY_regular :
    KaehlerDifferential.D R (EllipticAffineRing a b) (ellipticY R a b) =
      (3 * ellipticX R a b ^ 2 + algebraMap R (EllipticAffineRing a b) a) •
        ellipticRegularForm R a b h2 hD := by
  let S := EllipticAffineRing a b
  let x := ellipticX R a b
  let y := ellipticY R a b
  let A := algebraMap R S a
  let B := algebraMap R S b
  let D := KaehlerDifferential.D R S
  let c := (↑((hD.map (algebraMap R S)).unit⁻¹) : S)
  let t := (↑((h2.map (algebraMap R S)).unit⁻¹) : S)
  let U := 27 * B - 18 * A * x
  let V := 6 * A * x^2 - 9 * B * x + 4 * A^2
  have hc : c * (4*A^3 + 27*B^2) = 1 := by
    have h : ((hD.map (algebraMap R S)).unit : S) = 4*A^3 + 27*B^2 := by
      rw [IsUnit.unit_spec, map_add, map_mul, map_pow, map_mul, map_pow, map_ofNat, map_ofNat]
    rw [← h]; exact Units.inv_mul _
  have ht : t * 2 = 1 := by
    have h : ((h2.map (algebraMap R S)).unit : S) = 2 := by rw [IsUnit.unit_spec, map_ofNat]
    rw [← h]; exact Units.inv_mul _
  have he := ellipticXY_equation R a b
  change y^2 = x^3 + A*x + B at he
  have hRel : (2*y) • D y = (3*x^2+A) • D x := by
    have hh := congrArg D he
    have hA : D A = 0 := D.map_algebraMap a
    have hB : D B = 0 := D.map_algebraMap b
    simp only [map_add, Derivation.leibniz_pow, Derivation.leibniz, hA, hB, smul_zero, add_zero,
      ← Nat.cast_smul_eq_nsmul S] at hh
    simpa only [show (2-1 : ℕ)=1 by decide, show (3-1 : ℕ)=2 by decide, pow_one,
      Nat.cast_ofNat, smul_smul, ← add_smul] using hh
  change D y = (3*x^2+A) • ((c*t*U*y) • D x + (c*V) • D y)
  have hsum : (3*x^2+A) • ((c*t*U*y) • D x + (c*V) • D y) =
      ((3*x^2+A)*(c*t*U*y)) • D x + ((3*x^2+A)*(c*V)) • D y := by module
  rw [hsum]
  have hterm : ((3*x^2+A)*(c*t*U*y)) • D x = (c*t*U*y*(2*y)) • D y := by
    have hh := congrArg (fun ω : Ω[S⁄R] ↦ (c*t*U*y) • ω) hRel.symm
    convert hh using 1 <;> module
  rw [hterm]
  have hcombine : (c*t*U*y*(2*y)) • D y + ((3*x^2+A)*(c*V)) • D y =
      (c*t*U*y*(2*y)+(3*x^2+A)*(c*V)) • D y := by module
  rw [hcombine]
  have hcoeff : c*t*U*y*(2*y)+(3*x^2+A)*(c*V)=1 := by
    calc
      _ = c*(U*y^2+V*(3*x^2+A))+c*(t*2-1)*U*y^2 := by ring
      _ = 1 := by rw [ht, he]; rw [show U * (x^3+A*x+B) + V * (3*x^2+A) = 4*A^3+27*B^2 from shortCubic_bezout A B x, hc]; ring
  rw [hcoeff]
  module

/-- The two coordinate formulas extend to every regular function by the
universal derivation and the actual quotient presentation. -/
theorem elliptic_D_regular (f : EllipticAffineRing a b) :
    KaehlerDifferential.D R (EllipticAffineRing a b) f =
      ellipticAffineDerivation R a b f • ellipticRegularForm R a b h2 hD := by
  let S := EllipticAffineRing a b
  let D := KaehlerDifferential.D R S
  let E := ellipticAffineDerivation R a b
  let ω := ellipticRegularForm R a b h2 hD
  let q := Ideal.Quotient.mkₐ R (Ideal.span {ellipticAffineEquation a b})
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (Ideal.span {ellipticAffineEquation a b}) f
  change D (q p) = E (q p) • ω
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : q (C c) = algebraMap R S c := rfl
    rw [hc, D.map_algebraMap, E.map_algebraMap]
    module
  | add p p' hp hp' =>
    rw [map_add, map_add, map_add, hp, hp']
    module
  | mul_X p i hp =>
    have hi : D (q (X i)) = E (q (X i)) • ω := by
      fin_cases i
      · change _ = E (ellipticX R a b) • ω
        rw [ellipticAffineDerivation_X]
        exact elliptic_DX_regular R a b h2 hD
      · change _ = E (ellipticY R a b) • ω
        rw [ellipticAffineDerivation_Y]
        exact elliptic_DY_regular R a b h2 hD
    rw [map_mul, D.leibniz, E.leibniz, hp, hi]
    module

/-- The Kähler differential module of the punctured elliptic curve is free on
its everywhere regular invariant differential. -/
def ellipticFormEquiv : Ω[EllipticAffineRing a b⁄R] ≃ₗ[EllipticAffineRing a b] EllipticAffineRing a b := by
  let S := EllipticAffineRing a b
  let e := ellipticFormCoord R a b
  let inv : S →ₗ[S] Ω[S⁄R] := (LinearMap.id : S →ₗ[S] S).smulRight (ellipticRegularForm R a b h2 hD)
  have h : inv.comp e = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    ext f
    change inv (ellipticFormCoord R a b (KaehlerDifferential.D R S f)) = KaehlerDifferential.D R S f
    rw [ellipticFormCoord_D, elliptic_D_regular R a b h2 hD]
    rfl
  exact { e with
    invFun := inv
    left_inv := fun x ↦ DFunLike.congr_fun h x
    right_inv := by
      intro x
      change e (x • ellipticRegularForm R a b h2 hD) = x
      have hh := e.map_smul x (ellipticRegularForm R a b h2 hD)
      rw [ellipticFormCoord_regular] at hh
      exact hh.trans (by change x * 1 = x; exact mul_one x) }

end FormGenerator

/-- A polynomial in the actual x-coordinate, with its given coefficient ring. -/
def ellipticPolynomialEval : Polynomial R →ₐ[R] EllipticAffineRing a b :=
  Polynomial.aeval (ellipticX R a b)

theorem ellipticPolynomialEval_derivation (p : Polynomial R) :
    ellipticAffineDerivation R a b (ellipticPolynomialEval R a b p) =
      ellipticPolynomialEval R a b p.derivative * (2 * ellipticY R a b) := by
  let E := ellipticAffineDerivation R a b
  let e := ellipticPolynomialEval R a b
  induction p using Polynomial.induction_on with
  | C c => simp [ellipticPolynomialEval, Polynomial.derivative_C, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.derivative_add, map_add, hp, hq]
    ring
  | monomial n c hp =>
    change E (e (Polynomial.C c * Polynomial.X^(n+1))) = _
    rw [show Polynomial.C c * Polynomial.X^(n+1) =
      (Polynomial.C c * Polynomial.X^n) * Polynomial.X by ring]
    rw [map_mul, E.leibniz, Polynomial.derivative_mul, Polynomial.derivative_X,
      mul_one, map_add, map_mul]
    have hx : e Polynomial.X = ellipticX R a b := Polynomial.aeval_X _
    have hp' : E (e (Polynomial.C c) * e (Polynomial.X^n)) =
        e (Polynomial.derivative (Polynomial.C c * Polynomial.X^n)) * (2 * ellipticY R a b) := by
      rw [← map_mul]
      exact hp
    rw [hx, ellipticAffineDerivation_X, hp']
    simp only [map_mul, smul_eq_mul, e, ellipticPolynomialEval, Polynomial.aeval_X]
    ring

/-- The actual exact differential of `p(x)y` has the coefficient used in the
polynomial reduction module, in the genuine Kähler coordinate. -/
theorem ellipticExactOdd_realization (p : Polynomial R) :
    ellipticAffineDerivation R a b
      (ellipticPolynomialEval R a b p * ellipticY R a b) =
      ellipticPolynomialEval R a b
        (Polynomial.C 2 * (Polynomial.X^3 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
          p.derivative + (Polynomial.C 3 * Polynomial.X^2 + Polynomial.C a) * p) := by
  rw [Derivation.leibniz, ellipticPolynomialEval_derivation, ellipticAffineDerivation_Y]
  have he := ellipticXY_equation R a b
  simp only [ellipticPolynomialEval, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    smul_eq_mul, map_ofNat]
  rw [mul_comm (Polynomial.aeval (ellipticX R a b) p) _]
  linear_combination (2 * Polynomial.aeval (ellipticX R a b) p.derivative) * he

/-- Every regular function on the affine cubic is a polynomial in `x` plus
a polynomial in `x` times `y`. This follows inside the actual quotient ring. -/
theorem ellipticAffine_normalForm (f : EllipticAffineRing a b) :
    ∃ p q : Polynomial R, f = ellipticPolynomialEval R a b p +
      ellipticPolynomialEval R a b q * ellipticY R a b := by
  let e := ellipticPolynomialEval R a b
  let π := Ideal.Quotient.mkₐ R (Ideal.span {ellipticAffineEquation a b})
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (Ideal.span {ellipticAffineEquation a b}) f
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, 0, by simp [ellipticPolynomialEval]⟩
  | add f g hf hg =>
    obtain ⟨p,q,hp⟩ := hf
    obtain ⟨p',q',hp'⟩ := hg
    refine ⟨p+p',q+q',?_⟩
    rw [map_add, hp, hp', map_add, map_add]
    ring
  | mul_X f i hf =>
    obtain ⟨p,q,hp⟩ := hf
    fin_cases i
    · refine ⟨p*Polynomial.X,q*Polynomial.X,?_⟩
      rw [map_mul, hp, map_mul, map_mul]
      have hx : π (X 0) = e Polynomial.X := by simp [π,e,ellipticPolynomialEval,ellipticX]
      change (e p + e q * ellipticY R a b) * π (X 0) = e p * e Polynomial.X + e q * e Polynomial.X * ellipticY R a b
      rw [hx]
      ring
    · refine ⟨q * (Polynomial.X^3 + Polynomial.C a*Polynomial.X + Polynomial.C b),p,?_⟩
      rw [map_mul, hp, map_mul]
      have hy : π (X 1) = ellipticY R a b := rfl
      change (e p + e q * ellipticY R a b) * π (X 1) = e q * e _ + e p * ellipticY R a b
      rw [hy]
      have he := ellipticXY_equation R a b
      simp only [map_add,map_mul,map_pow,e,ellipticPolynomialEval,Polynomial.aeval_X,Polynomial.aeval_C]
      linear_combination (Polynomial.aeval (ellipticX R a b) q) * he

section RationalReduction
variable (K : Type*) [CommRing K] [IsDomain K] [CharZero K] [Algebra ℚ K] (A B : K)

omit [IsDomain K] [CharZero K] [Algebra ℚ K] in
/-- The polynomial exact odd operator maps to the coefficient of an actual exact
regular differential in the coordinate ring. -/
theorem ellipticExactOdd_realization_field (p : Polynomial K) :
    ellipticAffineDerivation K A B
      (ellipticPolynomialEval K A B p * ellipticY K A B) =
      ellipticPolynomialEval K A B (ellipticExactOdd K A B p) := by
  rw [ellipticExactOdd_realization, ellipticExactOdd_apply]
  congr 1
  simp [shortCubic, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_pow]

/-- Every actual regular function is the coefficient of an exact differential
plus a constant plus a scalar multiple of `x`. This is a real coordinate-ring
statement, obtained by applying both polynomial reductions. -/
theorem ellipticAffine_derivation_reduce (f : EllipticAffineRing A B) :
    ∃ g : EllipticAffineRing A B, ∃ c d : K,
      f = ellipticAffineDerivation K A B g + algebraMap K (EllipticAffineRing A B) c +
        algebraMap K (EllipticAffineRing A B) d * ellipticX K A B := by
  let e := ellipticPolynomialEval K A B
  let E := ellipticAffineDerivation K A B
  let x := ellipticX K A B
  let y := ellipticY K A B
  obtain ⟨p,q,hf⟩ := ellipticAffine_normalForm K A B f
  obtain ⟨s, hs⟩ := polynomial_exists_primitive K (Polynomial.C (algebraMap ℚ K (1 / 2 : ℚ)) * q)
  obtain ⟨t,r,hp,hr⟩ := ellipticOdd_normalForm K A B p
  have hrform : r = Polynomial.C (r.coeff 0) + Polynomial.X * Polynomial.C (r.coeff 1) := by
    apply Polynomial.ext
    intro n
    by_cases h0 : n = 0
    · subst n; simp
    · by_cases h1 : n = 1
      · subst n; simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hr.trans_lt (by omega))]
        have hX : (Polynomial.X : Polynomial K).coeff n = 0 := by
          rw [← Polynomial.monomial_one_one_eq_X, Polynomial.coeff_monomial]
          simp [Ne.symm h1]
        simp [Polynomial.coeff_add,Polynomial.coeff_C,h0,hX]
  have hsE : E (e s) = e q * y := by
    rw [ellipticPolynomialEval_derivation, hs, map_mul]
    have hc : e (Polynomial.C (algebraMap ℚ K (1 / 2 : ℚ))) =
        algebraMap K (EllipticAffineRing A B) (algebraMap ℚ K (1 / 2 : ℚ)) :=
      Polynomial.aeval_C _ _
    rw [hc]
    have hhalf : (algebraMap K (EllipticAffineRing A B) (algebraMap ℚ K (1 / 2 : ℚ))) * 2 = 1 := by
      rw [← map_ofNat (algebraMap K (EllipticAffineRing A B)) 2, ← map_mul,
        ← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
      rw [show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, map_one]
    calc
      _ = (algebraMap K (EllipticAffineRing A B) (algebraMap ℚ K (1 / 2 : ℚ)) * 2) * (e q * y) := by ring
      _ = _ := by rw [hhalf,one_mul]
  have htE : E (e t * y) = e (ellipticExactOdd K A B t) := ellipticExactOdd_realization_field K A B t
  refine ⟨e t * y + e s, r.coeff 0, r.coeff 1, ?_⟩
  rw [hf,hp,map_add,hrform,map_add]
  change e (ellipticExactOdd K A B t) + (e (Polynomial.C _) + e (Polynomial.X * Polynomial.C _)) + e q * y = _
  rw [map_mul]
  have hx : e Polynomial.X = x := Polynomial.aeval_X _
  have hc (c : K) : e (Polynomial.C c) = algebraMap K (EllipticAffineRing A B) c := by
    simp [e, ellipticPolynomialEval]
  rw [hx,hc,hc,E.map_add,htE,hsE]
  simp only [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X_mul]
  change _ = _ + _ + _ + _ * x
  norm_num
  ring

/-- The degree-one global algebraic de Rham quotient in invariant-form coordinates.
Since the Kähler module is free of rank one, there are no global two-forms. -/
abbrev EllipticAffineH1 := (EllipticAffineRing A B) ⧸
  LinearMap.range (ellipticAffineDerivation K A B).toLinearMap

/-- The classes of the invariant form and `x` times the invariant form span the
actual global degree-one quotient. Only spanning is asserted here. -/
theorem ellipticAffineH1_span :
    Submodule.span K (Set.range (![Submodule.Quotient.mk (1 : EllipticAffineRing A B),
      Submodule.Quotient.mk (ellipticX K A B)] : Fin 2 → EllipticAffineH1 K A B)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨g,c,d,hf⟩ := ellipticAffine_derivation_reduce K A B f
  let Q := (LinearMap.range (ellipticAffineDerivation K A B).toLinearMap).mkQ
  have hg : Q (ellipticAffineDerivation K A B g) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨g,rfl⟩
  have hq : Q f = c • Q 1 + d • Q (ellipticX K A B) := by
    rw [hf,map_add,map_add,hg]
    have hc : algebraMap K (EllipticAffineRing A B) c = c • (1 : EllipticAffineRing A B) := by
      exact (Algebra.smul_def c (1 : EllipticAffineRing A B)).trans (mul_one _ ) |>.symm
    have hd : algebraMap K (EllipticAffineRing A B) d * ellipticX K A B = d • ellipticX K A B :=
      (Algebra.smul_def _ _).symm
    rw [hc,hd,Q.map_smul,Q.map_smul,zero_add]
  rw [show Submodule.Quotient.mk f = Q f by rfl,hq]
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    exact Submodule.subset_span (Set.mem_range.mpr ⟨0,rfl⟩)
  · apply Submodule.smul_mem
    exact Submodule.subset_span (Set.mem_range.mpr ⟨1,rfl⟩)

/-- A two-dimensional upper bound on the actual global differential quotient,
without assuming the desired geometric cohomology dimension. -/
theorem ellipticAffineH1_finrank_le : Module.finrank K (EllipticAffineH1 K A B) ≤ 2 := by
  have h := finrank_le_of_span_eq_top (ellipticAffineH1_span K A B)
  simpa using h

section KaehlerReduction
variable (h2 : IsUnit (2 : K)) (hD : IsUnit (4 * A^3 + 27 * B^2))

/-- Every actual global Kähler one-form is exact plus a linear combination of the
regular invariant form and its product with the actual x-coordinate. -/
theorem ellipticKaehler_reduce (ω : Ω[EllipticAffineRing A B⁄K]) :
    ∃ g : EllipticAffineRing A B, ∃ c d : K,
      ω = KaehlerDifferential.D K (EllipticAffineRing A B) g +
        c • ellipticRegularForm K A B h2 hD +
        d • (ellipticX K A B • ellipticRegularForm K A B h2 hD) := by
  let S := EllipticAffineRing A B
  let e := ellipticFormEquiv K A B h2 hD
  let η := ellipticRegularForm K A B h2 hD
  obtain ⟨g,c,d,hg⟩ := ellipticAffine_derivation_reduce K A B (e ω)
  refine ⟨g,c,d,?_⟩
  apply e.injective
  have hη : e η = 1 := ellipticFormCoord_regular K A B h2 hD
  have hdx : e (KaehlerDifferential.D K S g) = ellipticAffineDerivation K A B g :=
    ellipticFormCoord_D K A B g
  have hc : e (c • η) = algebraMap K S c := by
    have hh : e (c • η) = c • e η := e.map_smul_of_tower c η
    rw [hη] at hh
    exact hh.trans ((Algebra.smul_def c (1 : S)).trans (mul_one _))
  have hd : e (d • (ellipticX K A B • η)) = algebraMap K S d * ellipticX K A B := by
    have h₁ : e (d • (ellipticX K A B • η)) = d • e (ellipticX K A B • η) :=
      e.map_smul_of_tower d (ellipticX K A B • η)
    have h₂ := e.map_smul (ellipticX K A B) η
    rw [hη] at h₂
    rw [h₂] at h₁
    exact h₁.trans (by
      have hx : ellipticX K A B • (1 : S) = ellipticX K A B := by change ellipticX K A B * 1 = _; rw [mul_one]
      rw [hx]
      exact Algebra.smul_def d (ellipticX K A B))
  rw [map_add,map_add,hdx,hc,hd]
  exact hg

/-- The degree-one quotient formed directly from the actual Kähler differential
module and the image of the universal derivation. -/
abbrev EllipticKaehlerH1 := Ω[EllipticAffineRing A B⁄K] ⧸
  LinearMap.range (KaehlerDifferential.D K (EllipticAffineRing A B)).toLinearMap

/-- The two actual regular forms span the global Kähler degree-one quotient. -/
theorem ellipticKaehlerH1_span :
    Submodule.span K (Set.range (![Submodule.Quotient.mk (ellipticRegularForm K A B h2 hD),
      Submodule.Quotient.mk (ellipticX K A B • ellipticRegularForm K A B h2 hD)] :
        Fin 2 → EllipticKaehlerH1 K A B)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨ω,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨g,c,d,hg⟩ := ellipticKaehler_reduce K A B h2 hD ω
  let Q := (LinearMap.range (KaehlerDifferential.D K (EllipticAffineRing A B)).toLinearMap).mkQ
  have hex : Q (KaehlerDifferential.D K (EllipticAffineRing A B) g) = 0 := by
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g,rfl⟩
  have hQ : Q ω = c • Q (ellipticRegularForm K A B h2 hD) +
      d • Q (ellipticX K A B • ellipticRegularForm K A B h2 hD) := by
    rw [hg,map_add,map_add,hex,map_smul,map_smul,zero_add]
  rw [show Submodule.Quotient.mk ω = Q ω by rfl,hQ]
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    exact Submodule.subset_span (Set.mem_range.mpr ⟨0,rfl⟩)
  · apply Submodule.smul_mem
    exact Submodule.subset_span (Set.mem_range.mpr ⟨1,rfl⟩)

include h2 hD in
theorem ellipticKaehlerH1_finrank_le : Module.finrank K (EllipticKaehlerH1 K A B) ≤ 2 := by
  simpa using finrank_le_of_span_eq_top (ellipticKaehlerH1_span K A B h2 hD)

end KaehlerReduction

end RationalReduction

end Bertrand325
