module

public import Bertrand325.EllipticSmooth
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open MvPolynomial

variable (K : Type*) [Field K] [CharZero K]

/-- The true affine parameter base where the discriminant is nonzero. -/
def ellipticParameterDiscriminant : MvPolynomial (Fin 2) K := 4*X 0^3+27*X 1^2
abbrev EllipticParameterRing := Localization.Away (ellipticParameterDiscriminant K)

/-- The two coefficient functions on the open parameter base. -/
def universalEllipticA : EllipticParameterRing K :=
  algebraMap (MvPolynomial (Fin 2) K) (EllipticParameterRing K) (X 0)
def universalEllipticB : EllipticParameterRing K :=
  algebraMap (MvPolynomial (Fin 2) K) (EllipticParameterRing K) (X 1)

omit [CharZero K] in
/-- The actual discriminant function is a unit on this base, by construction. -/
theorem universalEllipticDiscriminant_unit :
    IsUnit (4*universalEllipticA K^3+27*universalEllipticB K^2) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := EllipticParameterRing K)
    (ellipticParameterDiscriminant K)
  have h' : IsUnit (algebraMap (MvPolynomial (Fin 2) K) (EllipticParameterRing K)
    (4*X 0^3+27*X 1^2)) := h
  rw [map_add,map_mul,map_pow,map_mul,map_pow,map_ofNat,map_ofNat] at h'
  exact h'

theorem ellipticParameter_two_unit : IsUnit (2 : EllipticParameterRing K) := by
  have h : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_ofNat] using h.map (algebraMap K (EllipticParameterRing K))

/-- The genuine smooth affine elliptic family over the discriminant-open base. -/
theorem universalEllipticAffine_smooth :
    Algebra.Smooth (EllipticParameterRing K) (EllipticAffineRing (universalEllipticA K) (universalEllipticB K)) :=
  ellipticAffine_smooth (ellipticParameter_two_unit K) (universalEllipticDiscriminant_unit K)

omit [CharZero K] in
/-- The ground-field parameter base itself is smooth. -/
theorem ellipticParameter_smooth : Algebra.Smooth K (EllipticParameterRing K) := by
  let P := MvPolynomial (Fin 2) K
  let _ : Algebra.Smooth K P := ⟨inferInstance,inferInstance⟩
  let _ : Algebra.Smooth P (EllipticParameterRing K) :=
    Algebra.Smooth.of_isLocalization_Away (ellipticParameterDiscriminant K)
  exact Algebra.Smooth.comp K P (EllipticParameterRing K)

/-- Evaluation of the actual universal family at any nonsingular short cubic.
The map is defined on the localized base, not on an unspecified formal parameter. -/
def ellipticParameterEval {S : Type*} [CommRing S] [Algebra K S] (a b : S)
    (h : IsUnit (4*a^3+27*b^2)) : EllipticParameterRing K →ₐ[K] S :=
  IsLocalization.Away.liftAlgHom (ellipticParameterDiscriminant K)
    (f := MvPolynomial.aeval ![a,b]) (by
      simp only [ellipticParameterDiscriminant,map_add,map_mul,map_pow,MvPolynomial.aeval_X,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero,map_ofNat]
      exact h)

omit [CharZero K] in
@[simp] theorem ellipticParameterEval_A {S : Type*} [CommRing S] [Algebra K S] (a b : S)
    (h : IsUnit (4*a^3+27*b^2)) : ellipticParameterEval K a b h (universalEllipticA K) = a := by
  unfold ellipticParameterEval universalEllipticA
  rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  simp

omit [CharZero K] in
@[simp] theorem ellipticParameterEval_B {S : Type*} [CommRing S] [Algebra K S] (a b : S)
    (h : IsUnit (4*a^3+27*b^2)) : ellipticParameterEval K a b h (universalEllipticB K) = b := by
  unfold ellipticParameterEval universalEllipticB
  rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  simp

end Bertrand325
