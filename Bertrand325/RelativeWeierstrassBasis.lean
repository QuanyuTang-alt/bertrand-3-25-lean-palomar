module

public import Bertrand325.AffineOneFormHN
public import Bertrand325.WeierstrassRdim
public import Bertrand325.WeierstrassSnPair
public import Bertrand325.EllipticH1Basis

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℚ R]
variable (a b : R) (h₂ : IsUnit (2 : R)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2))

/-- Comparison of Kähler classes with degree-one de Rham cohomology of the family. -/
def weierstrassRelativeHNMap :
    EllipticKaehlerH1 R a b ≃ₗ[R] ((Cell.single (weierstrassAffineSFT a b h₂ hD)).HN 1) := by
  let S := EllipticAffineRing a b
  letI : Algebra.FinitePresentation R S := (ellipticAffine_smooth h₂ hD).finitePresentation
  letI : Algebra.FiniteType R S := inferInstance
  haveI : Smooth (SFT.aff R S).π := by
    change Smooth (Sp.map (algebraMap R S))
    rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (ellipticAffine_smooth h₂ hD)
  exact affineKaehlerHN R S (weierstrassAffine_rdim a b h₂ hD)

/-- The invariant regular form and its negative x multiple give a de Rham
basis over the full smooth Weierstrass coefficient ring. -/
def weierstrassRelativeBasis :
    Basis (Fin 2) R ((Cell.single (weierstrassAffineSFT a b h₂ hD)).HN 1) :=
  (Pi.basisFun R (Fin 2)).map ((LinearEquiv.finTwoArrow R R).trans
    ((ellipticKaehlerBasisEquiv R a b h₂ hD).trans (weierstrassRelativeHNMap a b h₂ hD)))

end Bertrand325
