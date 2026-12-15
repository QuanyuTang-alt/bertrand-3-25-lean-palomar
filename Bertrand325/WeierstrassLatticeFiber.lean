module

public import Bertrand325.EllipticPullback
public import Bertrand325.EllipticFamily
public import Bertrand325.WeierstrassBaseChange

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry

abbrev nomeCubicFiberA (τ : UpperHalfPlane) : ℂ := -(nomePeriodPair τ).g₂ / 4
abbrev nomeCubicFiberB (τ : UpperHalfPlane) : ℂ := -(nomePeriodPair τ).g₃ / 4

/-- The actual algebraic parameter of the cubic of the marked lattice. -/
def nomeCubicParameter (τ : UpperHalfPlane) : EllipticParameterRing ℚ →+* ℂ :=
  (ellipticParameterEval ℚ (nomeCubicFiberA τ) (nomeCubicFiberB τ)
    (nomeEllipticDiscriminantUnit τ)).toRingHom

@[simp] theorem nomeCubicParameter_A (τ : UpperHalfPlane) :
    nomeCubicParameter τ (universalEllipticA ℚ) = nomeCubicFiberA τ :=
  ellipticParameterEval_A ℚ _ _ (nomeEllipticDiscriminantUnit τ)

@[simp] theorem nomeCubicParameter_B (τ : UpperHalfPlane) :
    nomeCubicParameter τ (universalEllipticB ℚ) = nomeCubicFiberB τ :=
  ellipticParameterEval_B ℚ _ _ (nomeEllipticDiscriminantUnit τ)

/-- The actual projective fiber of the family at the lattice parameter
is the homogeneous short cubic with the lattice invariants. -/
def nomeCubicProjectiveFiberIso (τ : UpperHalfPlane) :
    weierstrassProjectiveScheme (nomeCubicFiberA τ) (nomeCubicFiberB τ) ≅
      pullback (Sp.map (nomeCubicParameter τ))
        (weierstrassProjectiveStructure (universalEllipticA ℚ) (universalEllipticB ℚ)) :=
  eqToIso (congrArg₂ weierstrassProjectiveScheme
    (nomeCubicParameter_A τ).symm (nomeCubicParameter_B τ).symm) ≪≫
      (weierstrassProjectiveStructure_baseChange (universalEllipticA ℚ)
        (universalEllipticB ℚ) (nomeCubicParameter τ)).isoPullback

end Bertrand325
