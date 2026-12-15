module

public import Bertrand325.EllipticLevelCover
public import Bertrand325.EllipticDifferenceRoots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial

variable {R : Type} [CommRing R]

/-- The first labelled root in the actual ordered-root algebra. -/
def ellipticOrderedRootFirst (a b : R) : EllipticOrderedRoots a b :=
  algebraMap (EllipticFirstRoot a b) (EllipticOrderedRoots a b)
    (AdjoinRoot.root (ellipticTorsionCubic a b))

/-- The second labelled root in the actual ordered-root algebra. -/
def ellipticOrderedRootSecond (a b : R) : EllipticOrderedRoots a b :=
  AdjoinRoot.root (ellipticTorsionQuadratic a b)

/-- The remaining labelled root is minus the sum of the first two. -/
def ellipticOrderedRootThird (a b : R) : EllipticOrderedRoots a b :=
  -ellipticOrderedRootFirst a b - ellipticOrderedRootSecond a b

/-- The coefficients of the cubic agree with the elementary symmetric
functions of these three actual labelled roots. -/
theorem ellipticOrderedRoots_coefficients (a b : R) :
    let u := ellipticOrderedRootFirst a b
    let v := ellipticOrderedRootSecond a b
    let w := ellipticOrderedRootThird a b
    let A := algebraMap R (EllipticOrderedRoots a b) a
    let B := algebraMap R (EllipticOrderedRoots a b) b
    u + v + w = 0 ∧ A = u * v + u * w + v * w ∧ B = -(u * v * w) := by
  let S := EllipticFirstRoot a b
  let T := EllipticOrderedRoots a b
  let e : S := AdjoinRoot.root (ellipticTorsionCubic a b)
  let u := ellipticOrderedRootFirst a b
  let v := ellipticOrderedRootSecond a b
  let w := ellipticOrderedRootThird a b
  let A := algebraMap R T a
  let B := algebraMap R T b
  have he : e ^ 3 + algebraMap R S a * e + algebraMap R S b = 0 := by
    have hz : aeval e (ellipticTorsionCubic a b) = 0 := by
      rw [show e = AdjoinRoot.root (ellipticTorsionCubic a b) from rfl,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa only [ellipticTorsionCubic, map_add, map_mul, map_pow, aeval_X, aeval_C] using hz
  have hfirst : u ^ 3 + A * u + B = 0 := by
    have h := congrArg (algebraMap S T) he
    simpa only [A, B, u, ellipticOrderedRootFirst, e, map_add, map_mul, map_pow, map_zero,
      ← IsScalarTower.algebraMap_apply R S T] using h
  have hsecond : v ^ 2 + u * v + (u ^ 2 + A) = 0 := by
    have hz : aeval v (ellipticTorsionQuadratic a b) = 0 := by
      rw [show v = AdjoinRoot.root (ellipticTorsionQuadratic a b) from rfl,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    change eval₂ (algebraMap S T) v
      (X ^ 2 + C e * X + C (e ^ 2 + algebraMap R S a)) = 0 at hz
    have hu : algebraMap S T e = u := rfl
    have hA : algebraMap S T (algebraMap R S a) = A :=
      (IsScalarTower.algebraMap_apply R S T a).symm
    simpa only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      map_add, map_pow, hu, hA] using hz
  have hw : w = -u - v := rfl
  change u + v + w = 0 ∧ A = u * v + u * w + v * w ∧ B = -(u * v * w)
  refine ⟨by rw [hw]; ring, ?_, ?_⟩
  · rw [hw]
    linear_combination hsecond
  · rw [hw]
    linear_combination hfirst - u * hsecond

/-- The three differences of the actual labelled roots are units on the
discriminant-open base. -/
theorem ellipticOrderedRoots_differences_areUnits {a b : R}
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    let u := ellipticOrderedRootFirst a b
    let v := ellipticOrderedRootSecond a b
    let w := ellipticOrderedRootThird a b
    IsUnit (u - v) ∧ IsUnit (u - w) ∧ IsUnit (v - w) := by
  obtain ⟨hsum, ha, hb⟩ := ellipticOrderedRoots_coefficients a b
  have hm : IsUnit (4 * (algebraMap R (EllipticOrderedRoots a b) a) ^ 3 +
      27 * (algebraMap R (EllipticOrderedRoots a b) b) ^ 2) := by
    simpa only [map_add, map_mul, map_pow, map_ofNat] using
      hD.map (algebraMap R (EllipticOrderedRoots a b))
  exact ellipticRootDifferences_areUnits hsum ha hb hm

/-- The actual level-four enhancement of the ordered-root chart. -/
abbrev EllipticLevelFourRoots (a b : R) :=
  let u := ellipticOrderedRootFirst a b
  let v := ellipticOrderedRootSecond a b
  let w := ellipticOrderedRootThird a b
  EllipticDifferenceRoots (u - v) (u - w) (v - w)

/-- The ordered-root chart followed by its three quadratic root covers is
finite étale over the original discriminant-open short-Weierstrass base. -/
theorem ellipticLevelFourRoots_finiteEtale {a b : R}
    (h₂ : IsUnit (2 : R)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    Module.Finite R (EllipticLevelFourRoots a b) ∧
      Algebra.Etale R (EllipticLevelFourRoots a b) := by
  let S := EllipticOrderedRoots a b
  let T := EllipticLevelFourRoots a b
  have h₂S : IsUnit (2 : S) := by
    simpa only [map_ofNat] using h₂.map (algebraMap R S)
  obtain ⟨hDiff₁, hDiff₂, hDiff₃⟩ := ellipticOrderedRoots_differences_areUnits hD
  obtain ⟨hSF, hSE⟩ := ellipticOrderedRoots_finiteEtale hD
  obtain ⟨hTF, hTE⟩ := ellipticDifferenceRoots_finiteEtale
    _ _ _ h₂S hDiff₁ hDiff₂ hDiff₃
  letI : Module.Finite R S := hSF
  letI : Algebra.Etale R S := hSE
  letI : Module.Finite S T := hTF
  letI : Algebra.Etale S T := hTE
  exact ⟨Module.Finite.trans S T, Algebra.Etale.comp R S T⟩

end Bertrand325
