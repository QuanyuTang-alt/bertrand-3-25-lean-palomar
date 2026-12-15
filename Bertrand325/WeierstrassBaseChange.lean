module

public import Bertrand325.WeierstrassProjectiveScheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A]

theorem weierstrassProjectiveIdeal_comap (a b : R) (c : R →+* A) :
    (weierstrassProjectiveIdeal a b).comap (prod.map (Sp.map c) (𝟙 (PSpace (Fin 3)))) =
      weierstrassProjectiveIdeal (c a) (c b) := by
  have h : MvPolynomial.map c (weierstrassHomogeneousEquation a b) =
      weierstrassHomogeneousEquation (c a) (c b) := by
    simp only [weierstrassHomogeneousEquation, map_sub, map_mul, map_pow,
      MvPolynomial.map_X, MvPolynomial.map_C]
  refine Scheme.IdealSheafData.ext_stalk fun t => ?_
  rw [Scheme.IdealSheafData.stalk_comap, weierstrassProjectiveIdeal_stalk,
    weierstrassProjectiveIdeal_stalk, Ideal.map_span, Set.image_singleton, ← h, PSpace.poly_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The morphism on relative projective cubics induced by change of coefficients. -/
def weierstrassProjectiveMap (a b : R) (c : R →+* A) :
    weierstrassProjectiveScheme (c a) (c b) ⟶ weierstrassProjectiveScheme a b := by
  let I := weierstrassProjectiveIdeal (c a) (c b)
  let J := weierstrassProjectiveIdeal a b
  let g := prod.map (Sp.map c) (𝟙 (PSpace (Fin 3)))
  refine IsClosedImmersion.lift J.subschemeι (I.subschemeι ≫ g) ?_
  rw [J.ker_subschemeι]
  change J ≤ I.map g
  exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr (weierstrassProjectiveIdeal_comap a b c).le

set_option backward.isDefEq.respectTransparency false in
theorem weierstrassProjectiveMap_comp_plane (a b : R) (c : R →+* A) :
    weierstrassProjectiveMap a b c ≫ (weierstrassProjectiveIdeal a b).subschemeι =
      (weierstrassProjectiveIdeal (c a) (c b)).subschemeι ≫
        prod.map (Sp.map c) (𝟙 (PSpace (Fin 3))) := by
  unfold weierstrassProjectiveMap
  exact IsClosedImmersion.lift_fac _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Taking the closed projective model commutes with arbitrary
coefficient base change. -/
theorem weierstrassProjectiveStructure_baseChange (a b : R) (c : R →+* A) :
    IsPullback (weierstrassProjectiveStructure (c a) (c b))
      (weierstrassProjectiveMap a b c) (Sp.map c) (weierstrassProjectiveStructure a b) := by
  have hs : IsPullback (weierstrassProjectiveIdeal (c a) (c b)).subschemeι
      (weierstrassProjectiveMap a b c) (prod.map (Sp.map c) (𝟙 (PSpace (Fin 3))))
      (weierstrassProjectiveIdeal a b).subschemeι := by
    refine isPullback_of_isClosedImmersion _ _ _ _ (weierstrassProjectiveMap_comp_plane _ _ _).symm ?_
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
    exact weierstrassProjectiveIdeal_comap a b c
  exact hs.paste_horiz (IsPullback.of_prod_fst_with_id (Sp.map c) (PSpace (Fin 3)))

end Bertrand325
