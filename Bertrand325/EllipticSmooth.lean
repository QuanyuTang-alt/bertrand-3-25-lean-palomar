module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.FinitePresentation
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325
open MvPolynomial

/-- The affine short Weierstrass equation, with the point at infinity removed. -/
def ellipticAffineEquation {R : Type*} [CommRing R] (a b : R) : MvPolynomial (Fin 2) R :=
  X 1 ^ 2 - (X 0 ^ 3 + C a * X 0 + C b)

/-- The actual coordinate ring of the punctured short Weierstrass model. -/
abbrev EllipticAffineRing {R : Type*} [CommRing R] (a b : R) :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span {ellipticAffineEquation a b}

/-- An explicit Bézout identity for the cubic and its derivative, valid over
any commutative ring. The constant is the negative of the cubic discriminant. -/
theorem shortCubic_bezout {R : Type*} [CommRing R] (a b x : R) :
    (27 * b - 18 * a * x) * (x ^ 3 + a * x + b) +
      (6 * a * x ^ 2 - 9 * b * x + 4 * a ^ 2) * (3 * x ^ 2 + a) =
        4 * a ^ 3 + 27 * b ^ 2 := by ring

/-- The actual short affine cubic has the infinitesimal lifting property when
its discriminant and two are invertible in the parameter ring. -/
theorem ellipticAffine_lift_equation {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {a b : R} (h2 : IsUnit (2 : R)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2))
    (I : Ideal S) (hI : I ^ 2 = ⊥) (v : Fin 2 → S ⧸ I)
    (hv : v 1 ^ 2 = v 0 ^ 3 + algebraMap R (S ⧸ I) a * v 0 + algebraMap R (S ⧸ I) b) :
    ∃ w : Fin 2 → S, (∀ i, Ideal.Quotient.mk I (w i) = v i) ∧
      w 1 ^ 2 = w 0 ^ 3 + algebraMap R S a * w 0 + algebraMap R S b := by
  classical
  choose u hu using fun i ↦ Ideal.Quotient.mk_surjective (I := I) (v i)
  let q := Ideal.Quotient.mk I
  let x := u 0
  let y := u 1
  let A := algebraMap R S a
  let B := algebraMap R S b
  let D := 4 * A ^ 3 + 27 * B ^ 2
  let E := (hD.map (algebraMap R S)).unit
  have hE : (E : S) = D := by
    change (hD.map (algebraMap R S)).unit.val = D
    rw [IsUnit.unit_spec, map_add, map_mul, map_pow, map_mul, map_pow, map_ofNat, map_ofNat]
  let T := (h2.map (algebraMap R S)).unit
  have hT : (T : S) = 2 := by
    change (h2.map (algebraMap R S)).unit.val = 2
    rw [IsUnit.unit_spec, map_ofNat]
  let c := (↑(E⁻¹) : S)
  let t := (↑(T⁻¹) : S)
  have hc : c * D = 1 := by rw [← hE]; exact Units.inv_mul E
  have ht : t * 2 = 1 := by rw [← hT]; exact Units.inv_mul T
  let U := 27 * B - 18 * A * x
  let V := 6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2
  let F := y ^ 2 - (x ^ 3 + A * x + B)
  have hF : q F = 0 := by
    simp only [F, x, y, A, B, q, map_sub, map_pow, map_add, map_mul, hu,
      Ideal.Quotient.mk_algebraMap]
    exact sub_eq_zero.mpr hv
  have hF2 : F ^ 2 = 0 := by
    have hmem : F ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hF
    have hh := Ideal.mul_mem_mul hmem hmem
    rw [← pow_two, ← pow_two, hI, Ideal.mem_bot] at hh
    exact hh
  let X := x + c * V * F
  let Y := y - c * t * U * y * F
  have hX : q X = v 0 := by simpa [X, hF, x] using hu 0
  have hY : q Y = v 1 := by simpa [Y, hF, y] using hu 1
  have he : Y ^ 2 - (X ^ 3 + A * X + B) = 0 := by
    have hBez := shortCubic_bezout A B x
    change U * (x ^ 3 + A * x + B) + V * (3 * x ^ 2 + A) = D at hBez
    have hlin : F - c * V * (3 * x ^ 2 + A) * F - c * U * y ^ 2 * F = 0 := by
      calc
        _ = (1 - c * D) * F - c * U * F ^ 2 := by
          rw [← hBez]
          dsimp only [F]
          ring
        _ = 0 := by rw [hc, hF2]; ring
    calc
      _ = (F - c * V * (3 * x ^ 2 + A) * F - c * U * y ^ 2 * F) +
        c * U * y ^ 2 * (1 - t * 2) * F +
        ((c * t * U * y) ^ 2 - 3 * x * (c * V) ^ 2 - (c * V) ^ 3 * F) * F ^ 2 := by
          dsimp only [X, Y, F]
          ring
      _ = 0 := by rw [hlin, ht, hF2]; ring
  exact ⟨![X, Y], by intro i; fin_cases i <;> assumption, sub_eq_zero.mp he⟩

/-- Smoothness of the real affine coordinate ring, not merely a pointwise
Jacobian condition. -/
theorem ellipticAffine_smooth {R : Type*} [CommRing R] {a b : R}
    (h2 : IsUnit (2 : R)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    Algebra.Smooth R (EllipticAffineRing a b) := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_,
    Algebra.FinitePresentation.quotient (Submodule.fg_span (by simp))⟩
  intro S _ _ I hI f
  let J := Ideal.span {ellipticAffineEquation a b}
  let d := Ideal.Quotient.mkₐ R J
  let v : Fin 2 → S ⧸ I := fun i ↦ f (d (X i))
  have hzero : aeval v (ellipticAffineEquation a b) = 0 := by
    have he : aeval v = f.comp d := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [v]
    rw [he, AlgHom.comp_apply]
    change f (Ideal.Quotient.mk J _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  have hv : v 1 ^ 2 = v 0 ^ 3 + algebraMap R (S ⧸ I) a * v 0 + algebraMap R (S ⧸ I) b :=
    sub_eq_zero.mp (by simpa [ellipticAffineEquation] using hzero)
  obtain ⟨w, hw, he⟩ := ellipticAffine_lift_equation h2 hD I hI v hv
  let g : EllipticAffineRing a b →ₐ[R] S := Ideal.Quotient.liftₐ J (aeval w) (by
    change J ≤ RingHom.ker (aeval w).toRingHom
    apply Ideal.span_le.mpr
    intro p hp
    have hp' : p = ellipticAffineEquation a b := Set.mem_singleton_iff.mp hp
    subst p
    exact RingHom.mem_ker.mpr (by simpa [ellipticAffineEquation] using sub_eq_zero.mpr he))
  refine ⟨g, ?_⟩
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change Ideal.Quotient.mk I (aeval w (X i)) = v i
  rw [aeval_X]
  exact hw i

end Bertrand325
