module

public import Bertrand325.RelativeWeierstrassBasis
public import Bertrand325.AffineOneFormBaseChange
public import Bertrand325.WeierstrassAffineRingCart

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence
open scoped KaehlerDifferential

variable {R A : Type} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℚ R]
  [CommRing A] [IsDomain A] [CharZero A] [Algebra ℚ A]
  (f : R →+* A) (a b : R)
  (h₂ : IsUnit (2 : R)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2))
  (h₂' : IsUnit (2 : A)) (hD' : IsUnit (4 * (f a) ^ 3 + 27 * (f b) ^ 2))

def weierstrassRelativeFrameForm {T : Type} [CommRing T]
    (a b : T) (h2 : IsUnit (2 : T)) (hDisc : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    Fin 2 → Ω[EllipticAffineRing a b⁄T] :=
  ![ellipticRegularForm T a b h2 hDisc,
    -(ellipticX T a b • ellipticRegularForm T a b h2 hDisc)]

def weierstrassAffineFormBaseChange :
    Ω[EllipticAffineRing a b⁄R] →ₛₗ[ellipticAffineSpecialization f a b]
      Ω[EllipticAffineRing (f a) (f b)⁄A] where
  toFun := ellipticFormSpecialization f a b h₂ hD h₂' hD'
  map_add' := map_add _
  map_smul' := ellipticFormSpecialization_smul f a b h₂ hD h₂' hD'

@[simp] theorem weierstrassAffineFormBaseChange_derivation (x : EllipticAffineRing a b) :
    weierstrassAffineFormBaseChange f a b h₂ hD h₂' hD' (KaehlerDifferential.D R _ x) =
      KaehlerDifferential.D A _ (ellipticAffineSpecialization f a b x) :=
  ellipticFormSpecialization_D f a b h₂ hD h₂' hD' x

theorem weierstrassRelativeFrameForm_specialize (j : Fin 2) :
    weierstrassAffineFormBaseChange f a b h₂ hD h₂' hD'
        (weierstrassRelativeFrameForm a b h₂ hD j) =
      weierstrassRelativeFrameForm (f a) (f b) h₂' hD' j := by
  fin_cases j
  · exact ellipticFormSpecialization_regular f a b h₂ hD h₂' hD'
  · change (ellipticFormSpecialization f a b h₂ hD h₂' hD') (-_) = -_
    rw [map_neg, ellipticFormSpecialization_x_regular]

section BasisVectors

set_option backward.isDefEq.respectTransparency false in
theorem weierstrassRelativeBasis_apply (j : Fin 2) :
    letI : Algebra.FinitePresentation R (EllipticAffineRing a b) :=
      (ellipticAffine_smooth h₂ hD).finitePresentation
    letI : Smooth (Sp.map (algebraMap R (EllipticAffineRing a b))) := by
      rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.smooth_algebraMap.mpr (ellipticAffine_smooth h₂ hD)
    weierstrassRelativeBasis a b h₂ hD j =
      affineKaehlerHN R (EllipticAffineRing a b) (weierstrassAffine_rdim a b h₂ hD)
        (Submodule.Quotient.mk (weierstrassRelativeFrameForm a b h₂ hD j)) := by
  letI : Algebra.FinitePresentation R (EllipticAffineRing a b) :=
    (ellipticAffine_smooth h₂ hD).finitePresentation
  letI : Smooth (Sp.map (algebraMap R (EllipticAffineRing a b))) := by
    rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (ellipticAffine_smooth h₂ hD)
  unfold weierstrassRelativeBasis
  simp only [Basis.map_apply, LinearEquiv.trans_apply, Pi.basisFun_apply]
  change (affineKaehlerHN R (EllipticAffineRing a b) (weierstrassAffine_rdim a b h₂ hD))
      (ellipticKaehlerBasisMap R a b h₂ hD (LinearEquiv.finTwoArrow R R (Pi.single j 1))) =
    (affineKaehlerHN R (EllipticAffineRing a b) (weierstrassAffine_rdim a b h₂ hD)) _
  apply congrArg (affineKaehlerHN R (EllipticAffineRing a b) (weierstrassAffine_rdim a b h₂ hD))
  unfold ellipticKaehlerBasisMap
  fin_cases j <;>
    simp [LinearEquiv.finTwoArrow, LinearMap.smulRight_apply, weierstrassRelativeFrameForm]

end BasisVectors

set_option maxHeartbeats 1600000 in
theorem weierstrassRelativeBasis_pull (j : Fin 2) :
    (Cell.Along.singleCart (weierstrassAffineRingCart a b f h₂ hD h₂' hD')).pullN 1
      (weierstrassRelativeBasis a b h₂ hD j) =
        weierstrassRelativeBasis (f a) (f b) h₂' hD' j := by
  let S := EllipticAffineRing a b
  let U := EllipticAffineRing (f a) (f b)
  letI : Algebra.FinitePresentation R S := (ellipticAffine_smooth h₂ hD).finitePresentation
  letI : Algebra.FinitePresentation A U := (ellipticAffine_smooth h₂' hD').finitePresentation
  letI : Smooth (Sp.map (algebraMap R S)) := by
    rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (ellipticAffine_smooth h₂ hD)
  letI : Smooth (Sp.map (algebraMap A U)) := by
    rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (ellipticAffine_smooth h₂' hD')
  have he := affineKaehlerHN_pull_mk f (ellipticAffineSpecialization f a b)
    (ellipticAffineSpecialization_square a b f)
    (weierstrassAffine_rdim a b h₂ hD) (weierstrassAffine_rdim (f a) (f b) h₂' hD')
    (weierstrassAffineFormBaseChange f a b h₂ hD h₂' hD')
    (weierstrassAffineFormBaseChange_derivation f a b h₂ hD h₂' hD')
    (weierstrassRelativeFrameForm a b h₂ hD j)
  rw [weierstrassRelativeFrameForm_specialize] at he
  rw [weierstrassRelativeBasis_apply, weierstrassRelativeBasis_apply]
  exact he

end Bertrand325
