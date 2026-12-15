module

public import Bertrand325.WeierstrassProjectiveScheme
public import Bertrand325.WeierstrassOpenAIECBase
public import OAI.NumberTheory.Transcendence.Modularity.EC.Scheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.ZeroIdeal
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Modularity
open MvPolynomial
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

theorem weierstrassShortEC_ideal (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    (weierstrassShortEC a b h2 hD).ideal = weierstrassProjectiveIdeal a b := by
  refine Scheme.IdealSheafData.ext_stalk fun p => ?_
  rw [EC.ideal, PSpace.stalk_zeroIdeal, Set.range_const,
    weierstrassShortEC_homogeneousEquation, weierstrassProjectiveIdeal_stalk]

/-- Identifies the verified projective model with the actual curve scheme
of the OpenAI marking library over the same coefficient ring. -/
def weierstrassShortEC_schemeIso (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    (weierstrassShortEC a b h2 hD).scheme.X ≅ weierstrassProjectiveScheme a b :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme (weierstrassShortEC_ideal a b h2 hD))

theorem weierstrassShortEC_schemeIso_over (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    (weierstrassShortEC_schemeIso a b h2 hD).hom ≫ weierstrassProjectiveStructure a b =
      (weierstrassShortEC a b h2 hD).scheme.π := by
  let I := (weierstrassShortEC a b h2 hD).ideal
  let J := weierstrassProjectiveIdeal a b
  have h (I J : (weierstrassProjectivePlane R).IdealSheafData) (hIJ : I = J) :
      eqToHom (congrArg Scheme.IdealSheafData.subscheme hIJ) ≫ J.subschemeι = I.subschemeι := by
    subst J
    simp
  change eqToHom (congrArg Scheme.IdealSheafData.subscheme (weierstrassShortEC_ideal a b h2 hD)) ≫
    J.subschemeι ≫ prod.fst = I.subschemeι ≫ prod.fst
  rw [← Category.assoc, h I J (weierstrassShortEC_ideal a b h2 hD)]

end Bertrand325
