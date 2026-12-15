module

public import Bertrand325.EllipticAffineSpecialization
public import Bertrand325.WeierstrassAffineBaseChange
public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

variable {R A : Type} [CommRing R] [CommRing A]

theorem ellipticAffineSpecialization_square (a b : R) (f : R →+* A) :
    (ellipticAffineSpecialization f a b).comp (algebraMap R (EllipticAffineRing a b)) =
      (algebraMap A (EllipticAffineRing (f a) (f b))).comp f := by
  apply RingHom.ext
  exact ellipticAffineSpecialization_mapScalar f a b

theorem ellipticAffineSpecialization_mk (a b : R) (f : R →+* A)
    (p : MvPolynomial (Fin 2) R) :
    ellipticAffineSpecialization f a b (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (Ideal.span {ellipticAffineEquation (f a) (f b)}) (MvPolynomial.map f p) :=
  rfl

/-- The actual smooth affine Weierstrass chart commutes with coefficient
base change via its polynomial coordinates. -/
theorem ellipticAffineSpecialization_pushout (a b : R) (f : R →+* A) :
    IsPushout (CommRingCat.ofHom (algebraMap R (EllipticAffineRing a b)))
      (CommRingCat.ofHom f) (CommRingCat.ofHom (ellipticAffineSpecialization f a b))
      (CommRingCat.ofHom (algebraMap A (EllipticAffineRing (f a) (f b)))) := by
  let I := Ideal.span ({ellipticAffineEquation a b} : Set (MvPolynomial (Fin 2) R))
  let J := Ideal.span ({ellipticAffineEquation (f a) (f b)} : Set (MvPolynomial (Fin 2) A))
  let g := ellipticAffineSpecialization f a b
  refine IsPushout.mk' (CommRingCat.hom_ext (ellipticAffineSpecialization_square a b f)) ?_ ?_
  · intro C v w hv hw
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    have he : v.hom.comp (Ideal.Quotient.mk J) = w.hom.comp (Ideal.Quotient.mk J) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hw) c
      · intro i
        have hXi : g (Ideal.Quotient.mk I (X i)) = Ideal.Quotient.mk J (X i) := by
          rw [ellipticAffineSpecialization_mk a b f (X i), map_X]
        change v.hom (Ideal.Quotient.mk J (X i)) = w.hom (Ideal.Quotient.mk J (X i))
        rw [← hXi]
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hv) (Ideal.Quotient.mk I (X i))
    exact DFunLike.congr_fun he z
  · intro C v w hw
    let e : MvPolynomial (Fin 2) A →+* C := eval₂Hom w.hom (fun i => v.hom (Ideal.Quotient.mk I (X i)))
    have he : e.comp (MvPolynomial.map f) = v.hom.comp (Ideal.Quotient.mk I) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change e (MvPolynomial.map f (MvPolynomial.C r)) = v.hom (Ideal.Quotient.mk I (MvPolynomial.C r))
        rw [map_C, show e (MvPolynomial.C (f r)) = w.hom (f r) by exact eval₂Hom_C ..]
        exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hw) r).symm
      · intro i
        change e (MvPolynomial.map f (X i)) = v.hom (Ideal.Quotient.mk I (X i))
        rw [map_X]
        exact eval₂Hom_X' w.hom (fun i => v.hom (Ideal.Quotient.mk I (X i))) i
    have hj : J ≤ RingHom.ker e := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      apply RingHom.mem_ker.mpr
      rw [show ellipticAffineEquation (f a) (f b) = MvPolynomial.map f (ellipticAffineEquation a b)
        from (map_ellipticAffineEquation f a b).symm]
      change (e.comp (MvPolynomial.map f)) (ellipticAffineEquation a b) = 0
      rw [he, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
    let l := Ideal.Quotient.lift J e (fun x hx => hj hx)
    refine ⟨CommRingCat.ofHom l, ?_, ?_⟩
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      change l (g (Ideal.Quotient.mk I z)) = v.hom (Ideal.Quotient.mk I z)
      rw [ellipticAffineSpecialization_mk a b f z]
      exact DFunLike.congr_fun he z
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      change e (MvPolynomial.C c) = w.hom c
      exact eval₂Hom_C ..

def weierstrassAffineRingCart (a b : R) (f : R →+* A)
    (h2 : IsUnit (2 : R)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2))
    (h2' : IsUnit (2 : A)) (hD' : IsUnit (4 * (f a) ^ 3 + 27 * (f b) ^ 2)) :
    SFT.Cart (Sp.map f) (weierstrassAffineSFT (f a) (f b) h2' hD')
      (weierstrassAffineSFT a b h2 hD) :=
  ⟨Sp.map (ellipticAffineSpecialization f a b),
    isPullback_SpecMap_of_isPushout _ _ _ _ (ellipticAffineSpecialization_pushout a b f)⟩

end Bertrand325
