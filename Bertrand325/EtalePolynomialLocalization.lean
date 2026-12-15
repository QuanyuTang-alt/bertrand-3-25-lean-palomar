module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A one-equation affine chart localized at a polynomial multiple of the
derivative. The defining polynomial may be nonmonic. -/
abbrev PolynomialJacobianChart (f g : R[X]) :=
  Localization.Away (AdjoinRoot.mk f (g * f.derivative))

def polynomialJacobianRoot (f g : R[X]) : PolynomialJacobianChart f g :=
  algebraMap (AdjoinRoot f) _ (AdjoinRoot.root f)

theorem polynomialJacobianRoot_relation (f g : R[X]) :
    aeval (polynomialJacobianRoot f g) f = 0 := by
  rw [polynomialJacobianRoot, aeval_algebraMap_apply, AdjoinRoot.aeval_eq,
    AdjoinRoot.mk_self, map_zero]

theorem polynomialJacobianRoot_unit (f g : R[X]) :
    IsUnit (aeval (polynomialJacobianRoot f g) (g * f.derivative)) := by
  rw [polynomialJacobianRoot, aeval_algebraMap_apply, AdjoinRoot.aeval_eq]
  exact IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.mk f (g * f.derivative))

/-- Evaluation on a root at which the inverted polynomial is a unit. -/
def polynomialJacobianLift (f g : R[X]) (x : S) (h : aeval x f = 0)
    (hu : IsUnit (aeval x (g * f.derivative))) : PolynomialJacobianChart f g →ₐ[R] S := by
  let a := Algebra.ofId R S
  have ha : eval₂ a x f = 0 := h
  refine IsLocalization.Away.liftAlgHom (AdjoinRoot.mk f (g * f.derivative))
    (f := AdjoinRoot.liftAlgHom f a x ha) ?_
  rw [AdjoinRoot.liftAlgHom_mk]
  exact hu

theorem polynomialJacobianLift_root (f g : R[X]) (x : S) (h : aeval x f = 0)
    (hu : IsUnit (aeval x (g * f.derivative))) :
    polynomialJacobianLift f g x h hu (polynomialJacobianRoot f g) = x := by
  rw [polynomialJacobianLift, polynomialJacobianRoot, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId R S) x h

theorem polynomialJacobianChart_hom_ext (f g : R[X])
    {p q : PolynomialJacobianChart f g →ₐ[R] S}
    (h : p (polynomialJacobianRoot f g) = q (polynomialJacobianRoot f g)) : p = q := by
  apply Localization.algHom_ext (Submonoid.powers (AdjoinRoot.mk f (g * f.derivative)))
  exact AdjoinRoot.algHom_ext h

theorem polynomialJacobianChart_formallyEtale (f g : R[X]) :
    Algebra.FormallyEtale R (PolynomialJacobianChart f g) := by
  refine Algebra.FormallyEtale.iff_comp_bijective.mpr ?_
  intro B _ _ I hI
  let z := polynomialJacobianRoot f g
  let q := Ideal.Quotient.mkₐ R I
  have hnil : IsNilpotent I := ⟨2, hI⟩
  have hsquare (x : B) (hx : x ∈ I) : x ^ 2 = 0 := hI.le (Ideal.pow_mem_pow hx _)
  have hroot {D : Type u} [CommRing D] [Algebra R D]
      (u : PolynomialJacobianChart f g →ₐ[R] D) : aeval (u z) f = 0 := by
    rw [aeval_algHom_apply, polynomialJacobianRoot_relation, map_zero]
  have hunit {D : Type u} [CommRing D] [Algebra R D]
      (u : PolynomialJacobianChart f g →ₐ[R] D) : IsUnit (aeval (u z) (g * f.derivative)) := by
    rw [aeval_algHom_apply]
    exact (polynomialJacobianRoot_unit f g).map u
  constructor
  · intro u v huv
    apply polynomialJacobianChart_hom_ext f g
    let t := u z - v z
    have ht : t ∈ I := Ideal.Quotient.eq.mp (congrArg (fun j => j z) huv)
    have heq : v z + t = u z := by dsimp [t]; ring
    have he := aeval_add_of_sq_eq_zero f (v z) t (hsquare t ht)
    rw [heq, hroot u, hroot v, zero_add] at he
    have hu := hunit v
    rw [map_mul] at hu
    have hd := ((Commute.all _ _).isUnit_mul_iff.mp hu).2
    have hc : (↑hd.unit⁻¹ : B) * aeval (v z) f.derivative = 1 :=
      (congrArg (fun b : B => (↑hd.unit⁻¹ : B) * b) hd.unit_spec).symm.trans hd.unit.inv_mul
    have ht0 : t = 0 := by
      calc
        t = (↑hd.unit⁻¹ : B) * (aeval (v z) f.derivative * t) := by
          rw [← mul_assoc, hc, one_mul]
        _ = 0 := by rw [← he, mul_zero]
    exact sub_eq_zero.mp ht0
  · intro u
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u z)
    have hqx : q x = u z := hx
    have hfx : aeval x f ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (aeval x f) = 0
      rw [← aeval_algHom_apply, hqx, hroot u]
    have hux : IsUnit (aeval x (g * f.derivative)) := by
      apply hnil.isUnit_quotient_mk_iff.mp
      change IsUnit (q (aeval x (g * f.derivative)))
      rw [← aeval_algHom_apply, hqx]
      exact hunit u
    have hd := ((Commute.all _ _).isUnit_mul_iff.mp (map_mul (aeval x) g f.derivative ▸ hux)).2
    let ε := -(aeval x f * (↑hd.unit⁻¹ : B))
    have hε : ε ∈ I := I.neg_mem (I.mul_mem_right _ hfx)
    have hεq : q ε = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hε
    have hqcorrect : q (x + ε) = u z := by rw [map_add, hεq, add_zero, hqx]
    have hcorrect : aeval (x + ε) f = 0 := by
      rw [aeval_add_of_sq_eq_zero f x ε (hsquare ε hε)]
      have hcancel : aeval x f.derivative * (↑hd.unit⁻¹ : B) = 1 :=
        (congrArg (fun b : B => b * (↑hd.unit⁻¹ : B)) hd.unit_spec).symm.trans hd.unit.mul_inv
      rw [show aeval x f.derivative * ε =
        -(aeval x f * (aeval x f.derivative * (↑hd.unit⁻¹ : B))) by dsimp [ε]; ring,
        hcancel, mul_one, add_neg_cancel]
    have hucorrect : IsUnit (aeval (x + ε) (g * f.derivative)) := by
      apply hnil.isUnit_quotient_mk_iff.mp
      change IsUnit (q (aeval (x + ε) (g * f.derivative)))
      rw [← aeval_algHom_apply, hqcorrect]
      exact hunit u
    refine ⟨polynomialJacobianLift f g (x + ε) hcorrect hucorrect, ?_⟩
    apply polynomialJacobianChart_hom_ext f g
    rw [AlgHom.comp_apply, polynomialJacobianLift_root]
    exact hqcorrect

theorem polynomialJacobianChart_etale (f g : R[X]) :
    Algebra.Etale R (PolynomialJacobianChart f g) where
  formallyEtale := polynomialJacobianChart_formallyEtale f g
  finitePresentation := by
    letI : Algebra.FinitePresentation R (AdjoinRoot f) :=
      Algebra.FinitePresentation.quotient (Submodule.fg_span (by simp))
    letI : Algebra.FinitePresentation (AdjoinRoot f) (PolynomialJacobianChart f g) :=
      IsLocalization.Away.finitePresentation (AdjoinRoot.mk f (g * f.derivative))
    exact Algebra.FinitePresentation.trans R (AdjoinRoot f) _

end Bertrand325
