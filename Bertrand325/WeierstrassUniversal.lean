module

public import Bertrand325.EllipticFamily
public import Bertrand325.EllipticLevelFourCover
public import Bertrand325.WeierstrassBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry

variable (K : Type) [Field K] [CharZero K]

abbrev UniversalWeierstrassLevelRing :=
  EllipticLevelFourRoots (universalEllipticA K) (universalEllipticB K)

def universalWeierstrassLevelMap :
    Sp (UniversalWeierstrassLevelRing K) ⟶ Sp (EllipticParameterRing K) :=
  Sp.map (algebraMap (EllipticParameterRing K) (UniversalWeierstrassLevelRing K))

theorem universalWeierstrassLevelMap_finite :
    IsFinite (universalWeierstrassLevelMap K) := by
  unfold universalWeierstrassLevelMap Sp.map
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr ((ellipticLevelFourRoots_finiteEtale
    (ellipticParameter_two_unit K) (universalEllipticDiscriminant_unit K)).1)

theorem universalWeierstrassLevelMap_etale :
    Etale (universalWeierstrassLevelMap K) := by
  unfold universalWeierstrassLevelMap Sp.map
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr ((ellipticLevelFourRoots_finiteEtale
    (ellipticParameter_two_unit K) (universalEllipticDiscriminant_unit K)).2)

def universalWeierstrassLevelA : UniversalWeierstrassLevelRing K :=
  algebraMap _ _ (universalEllipticA K)

def universalWeierstrassLevelB : UniversalWeierstrassLevelRing K :=
  algebraMap _ _ (universalEllipticB K)

theorem universalWeierstrassLevelTwo_unit : IsUnit (2 : UniversalWeierstrassLevelRing K) := by
  simpa only [map_ofNat] using
    (ellipticParameter_two_unit K).map
      (algebraMap (EllipticParameterRing K) (UniversalWeierstrassLevelRing K))

theorem universalWeierstrassLevelDiscriminant_unit :
    IsUnit (4 * universalWeierstrassLevelA K ^ 3 + 27 * universalWeierstrassLevelB K ^ 2) := by
  simpa only [universalWeierstrassLevelA, universalWeierstrassLevelB, map_add, map_mul, map_pow,
    map_ofNat] using (universalEllipticDiscriminant_unit K).map
      (algebraMap (EllipticParameterRing K) (UniversalWeierstrassLevelRing K))

/-- The actual projective model after base change to the finite étale
cover adjoining the ordered roots and their square-root differences. -/
theorem universalWeierstrassProjective_levelPullback :
    IsPullback (weierstrassProjectiveStructure (universalWeierstrassLevelA K)
        (universalWeierstrassLevelB K))
      (weierstrassProjectiveMap (universalEllipticA K) (universalEllipticB K)
        (algebraMap (EllipticParameterRing K) (UniversalWeierstrassLevelRing K)))
      (universalWeierstrassLevelMap K)
      (weierstrassProjectiveStructure (universalEllipticA K) (universalEllipticB K)) :=
  weierstrassProjectiveStructure_baseChange _ _ _

end Bertrand325
