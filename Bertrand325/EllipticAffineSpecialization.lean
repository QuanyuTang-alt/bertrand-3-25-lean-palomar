module

public import Bertrand325.EllipticDifferential
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial
open scoped KaehlerDifferential

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Specializing the coefficients commutes with the actual short
Weierstrass equation. -/
theorem map_ellipticAffineEquation (f : R →+* S) (a b : R) :
    MvPolynomial.map f (ellipticAffineEquation a b) = ellipticAffineEquation (f a) (f b) := by
  simp [ellipticAffineEquation]

/-- The coefficient specialization on the actual affine coordinate ring. -/
def ellipticAffineSpecialization (f : R →+* S) (a b : R) :
    EllipticAffineRing a b →+* EllipticAffineRing (f a) (f b) := by
  let I := Ideal.span ({ellipticAffineEquation a b} : Set (MvPolynomial (Fin 2) R))
  let J := Ideal.span ({ellipticAffineEquation (f a) (f b)} : Set (MvPolynomial (Fin 2) S))
  let g := (Ideal.Quotient.mk J).comp (MvPolynomial.map f)
  apply Ideal.Quotient.lift I g
  suffices I ≤ RingHom.ker g from fun _ h => this h
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change ellipticAffineEquation a b ∈ RingHom.ker g
  apply RingHom.mem_ker.mpr
  change Ideal.Quotient.mk J (MvPolynomial.map f (ellipticAffineEquation a b)) = 0
  rw [map_ellipticAffineEquation]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

@[simp] theorem ellipticAffineSpecialization_mapX (f : R →+* S) (a b : R) :
    ellipticAffineSpecialization f a b (ellipticX R a b) = ellipticX S (f a) (f b) := by
  let J := Ideal.span ({ellipticAffineEquation (f a) (f b)} : Set (MvPolynomial (Fin 2) S))
  change Ideal.Quotient.mk J (MvPolynomial.map f (X 0)) = Ideal.Quotient.mk J (X 0)
  rw [map_X]

@[simp] theorem ellipticAffineSpecialization_mapY (f : R →+* S) (a b : R) :
    ellipticAffineSpecialization f a b (ellipticY R a b) = ellipticY S (f a) (f b) := by
  let J := Ideal.span ({ellipticAffineEquation (f a) (f b)} : Set (MvPolynomial (Fin 2) S))
  change Ideal.Quotient.mk J (MvPolynomial.map f (X 1)) = Ideal.Quotient.mk J (X 1)
  rw [map_X]

@[simp] theorem ellipticAffineSpecialization_mapScalar (f : R →+* S) (a b r : R) :
    ellipticAffineSpecialization f a b (algebraMap R _ r) =
      algebraMap S (EllipticAffineRing (f a) (f b)) (f r) := by
  let J := Ideal.span ({ellipticAffineEquation (f a) (f b)} : Set (MvPolynomial (Fin 2) S))
  change Ideal.Quotient.mk J (MvPolynomial.map f (C r)) = Ideal.Quotient.mk J (C (f r))
  rw [map_C]

/-- The actual tangent derivation commutes with coefficient specialization. -/
theorem ellipticAffineSpecialization_derivation (f : R →+* S) (a b : R)
    (x : EllipticAffineRing a b) :
    ellipticAffineSpecialization f a b (ellipticAffineDerivation R a b x) =
      ellipticAffineDerivation S (f a) (f b) (ellipticAffineSpecialization f a b x) := by
  let J := Ideal.span ({ellipticAffineEquation a b} : Set (MvPolynomial (Fin 2) R))
  let e := Ideal.Quotient.mkₐ R J
  let g := ellipticAffineSpecialization f a b
  let D := ellipticAffineDerivation R a b
  let D' := ellipticAffineDerivation S (f a) (f b)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R J x
  change g (D (e p)) = D' (g (e p))
  have hX (i : Fin 2) : g (D (e (X i))) = D' (g (e (X i))) := by
    fin_cases i
    · change g (D (ellipticX R a b)) = D' (g (ellipticX R a b))
      simp only [g, D, D', ellipticAffineDerivation_X, map_mul, map_ofNat,
        ellipticAffineSpecialization_mapX, ellipticAffineSpecialization_mapY]
    · change g (D (ellipticY R a b)) = D' (g (ellipticY R a b))
      simp only [g, D, D', ellipticAffineDerivation_Y, map_add, map_mul, map_pow,
        map_ofNat, ellipticAffineSpecialization_mapX, ellipticAffineSpecialization_mapY,
        ellipticAffineSpecialization_mapScalar]
  induction p using MvPolynomial.induction_on with
  | C c =>
    change g (D (e (algebraMap R _ c))) = D' (g (e (algebraMap R _ c)))
    rw [e.commutes, D.map_algebraMap, map_zero]
    change 0 = D' (ellipticAffineSpecialization f a b (algebraMap R _ c))
    rw [ellipticAffineSpecialization_mapScalar, D'.map_algebraMap]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

section Smooth

variable (f : R →+* S) (a b : R)
  (h₂ : IsUnit (2 : R)) (hΔ : IsUnit (4 * a ^ 3 + 27 * b ^ 2))
  (h₂' : IsUnit (2 : S)) (hΔ' : IsUnit (4 * (f a) ^ 3 + 27 * (f b) ^ 2))

/-- The induced map of relative Kähler modules in invariant-form coordinates.
It intertwines the universal derivations. -/
def ellipticFormSpecialization :
    Ω[EllipticAffineRing a b⁄R] →+ Ω[EllipticAffineRing (f a) (f b)⁄S] :=
  (ellipticFormEquiv S (f a) (f b) h₂' hΔ').symm.toAddEquiv.toAddMonoidHom.comp
    ((ellipticAffineSpecialization f a b).toAddMonoidHom.comp
      (ellipticFormEquiv R a b h₂ hΔ).toAddEquiv.toAddMonoidHom)

local notation "φ" => ellipticFormSpecialization f a b h₂ hΔ h₂' hΔ'

@[simp] theorem ellipticFormSpecialization_D (x : EllipticAffineRing a b) :
    φ (KaehlerDifferential.D R _ x) =
      KaehlerDifferential.D S _ (ellipticAffineSpecialization f a b x) := by
  let e := ellipticFormEquiv S (f a) (f b) h₂' hΔ'
  apply e.injective
  change e (e.symm _) = ellipticFormCoord S (f a) (f b)
    (KaehlerDifferential.D S _ (ellipticAffineSpecialization f a b x))
  rw [e.apply_symm_apply]
  change ellipticAffineSpecialization f a b (ellipticFormCoord R a b
    (KaehlerDifferential.D R _ x)) = _
  rw [ellipticFormCoord_D, ellipticFormCoord_D]
  exact ellipticAffineSpecialization_derivation f a b x

@[simp] theorem ellipticFormSpecialization_smul
    (x : EllipticAffineRing a b) (ω : Ω[EllipticAffineRing a b⁄R]) :
    φ (x • ω) = ellipticAffineSpecialization f a b x • φ ω := by
  let e := ellipticFormEquiv S (f a) (f b) h₂' hΔ'
  let d := ellipticFormEquiv R a b h₂ hΔ
  let g := ellipticAffineSpecialization f a b
  change e.symm (g (d (x • ω))) = g x • e.symm (g (d ω))
  rw [d.map_smul, smul_eq_mul, map_mul, ← smul_eq_mul, e.symm.map_smul]

/-- The invariant form used by the moving frame specializes to the actual
invariant form of the fiber. -/
theorem ellipticFormSpecialization_regular :
    φ (ellipticRegularForm R a b h₂ hΔ) = ellipticRegularForm S (f a) (f b) h₂' hΔ' := by
  let e := ellipticFormEquiv S (f a) (f b) h₂' hΔ'
  apply e.injective
  change e (e.symm (ellipticAffineSpecialization f a b
    (ellipticFormCoord R a b (ellipticRegularForm R a b h₂ hΔ)))) =
    ellipticFormCoord S (f a) (f b) (ellipticRegularForm S (f a) (f b) h₂' hΔ')
  rw [e.apply_symm_apply, ellipticFormCoord_regular, map_one, ellipticFormCoord_regular]

/-- The second frame vector specializes to the invariant form times the actual
x-coordinate of the fiber. -/
theorem ellipticFormSpecialization_x_regular :
    φ (ellipticX R a b • ellipticRegularForm R a b h₂ hΔ) =
      ellipticX S (f a) (f b) • ellipticRegularForm S (f a) (f b) h₂' hΔ' := by
  rw [ellipticFormSpecialization_smul, ellipticAffineSpecialization_mapX,
    ellipticFormSpecialization_regular]

end Smooth

end Bertrand325
