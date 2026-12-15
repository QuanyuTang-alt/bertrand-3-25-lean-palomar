module

public import Bertrand325.EllipticLevelFourCover
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- The universal ordered-root algebra evaluates on every ordered splitting
of the short Weierstrass equation, with the prescribed labels. -/
theorem exists_ellipticOrderedRoots_eval (a b : R) (u v w : S)
    (h₀ : u + v + w = 0)
    (ha : algebraMap R S a = u * v + u * w + v * w)
    (hb : algebraMap R S b = -(u * v * w)) :
    ∃ f : EllipticOrderedRoots a b →ₐ[R] S,
      f (ellipticOrderedRootFirst a b) = u ∧
      f (ellipticOrderedRootSecond a b) = v ∧
      f (ellipticOrderedRootThird a b) = w := by
  let A := EllipticFirstRoot a b
  let P := ellipticTorsionCubic a b
  let Q := ellipticTorsionQuadratic a b
  have hP : P.eval₂ (algebraMap R S) u = 0 := by
    simp only [P, ellipticTorsionCubic, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, ha, hb]
    linear_combination u ^ 2 * h₀
  let f₁ : A →ₐ[R] S := AdjoinRoot.liftAlgHom P (Algebra.ofId R S) u hP
  have hf₁ : f₁ (AdjoinRoot.root P) = u := AdjoinRoot.liftAlgHom_root ..
  have hQ : Q.eval₂ (↑f₁ : A →+* S) v = 0 := by
    change eval₂ (↑f₁ : A →+* S) v (X ^ 2 + C (AdjoinRoot.root P) * X +
      C (AdjoinRoot.root P ^ 2 + algebraMap R A a)) = 0
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, map_add, map_pow]
    change v ^ 2 + f₁ (AdjoinRoot.root P) * v +
      (f₁ (AdjoinRoot.root P) ^ 2 + f₁ (algebraMap R A a)) = 0
    rw [hf₁, f₁.commutes, ha]
    linear_combination (u + v) * h₀
  let f₂ : EllipticOrderedRoots a b →ₐ[R] S := AdjoinRoot.liftAlgHom Q f₁ v hQ
  have hu : f₂ (ellipticOrderedRootFirst a b) = u := by
    change AdjoinRoot.liftAlgHom Q f₁ v hQ (AdjoinRoot.of Q (AdjoinRoot.root P)) = u
    exact (AdjoinRoot.liftAlgHom_of Q f₁ v hQ (AdjoinRoot.root P)).trans hf₁
  have hv : f₂ (ellipticOrderedRootSecond a b) = v := AdjoinRoot.liftAlgHom_root ..
  refine ⟨f₂, hu, hv, ?_⟩
  rw [ellipticOrderedRootThird, map_sub, map_neg, hu, hv]
  linear_combination -h₀

/-- Square-root evaluation reads the prescribed three square roots. -/
theorem ellipticDifferenceRootsEval_generators
    (a b c : R) (r s t : S)
    (hr : r ^ 2 = algebraMap R S a) (hs : s ^ 2 = algebraMap R S b)
    (ht : t ^ 2 = algebraMap R S c) :
    let f := ellipticDifferenceRootsEval a b c r s t hr hs ht
    f (ellipticFirstDifferenceSqrt a b c) = r ∧
      f (ellipticSecondDifferenceSqrt a b c) = s ∧
      f (ellipticThirdDifferenceSqrt a b c) = t := by
  dsimp only
  let A := EllipticFirstDifferenceRoot a
  let B := EllipticSecondDifferenceRoot a b
  let p₁ : R[X] := X ^ 2 - C a
  let p₂ : A[X] := X ^ 2 - C (algebraMap R A b)
  let p₃ : B[X] := X ^ 2 - C (algebraMap R B c)
  have h₁ : eval₂ (↑(Algebra.ofId R S) : R →+* S) r p₁ = 0 := by
    simp only [p₁, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_eq_zero.mpr hr
  let f₁ : A →ₐ[R] S := AdjoinRoot.liftAlgHom p₁ (Algebra.ofId R S) r h₁
  have h₂ : eval₂ (↑f₁ : A →+* S) s p₂ = 0 := by
    simp only [p₂, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_eq_zero.mpr (hs.trans (f₁.commutes b).symm)
  let f₂ : B →ₐ[R] S := AdjoinRoot.liftAlgHom p₂ f₁ s h₂
  have h₃ : eval₂ (↑f₂ : B →+* S) t p₃ = 0 := by
    simp only [p₃, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_eq_zero.mpr (ht.trans (f₂.commutes c).symm)
  let f₃ : EllipticDifferenceRoots a b c →ₐ[R] S := AdjoinRoot.liftAlgHom p₃ f₂ t h₃
  change f₃ (ellipticFirstDifferenceSqrt a b c) = r ∧
    f₃ (ellipticSecondDifferenceSqrt a b c) = s ∧ f₃ (ellipticThirdDifferenceSqrt a b c) = t
  refine ⟨?_, ?_, ?_⟩
  · unfold ellipticFirstDifferenceSqrt
    rw [IsScalarTower.algebraMap_apply A B (EllipticDifferenceRoots a b c)]
    change f₃ (AdjoinRoot.of p₃ (AdjoinRoot.of p₂ (AdjoinRoot.root p₁))) = r
    exact (AdjoinRoot.liftAlgHom_of p₃ f₂ t h₃ _).trans
      ((AdjoinRoot.liftAlgHom_of p₂ f₁ s h₂ _).trans
        (AdjoinRoot.liftAlgHom_root p₁ (Algebra.ofId R S) r h₁))
  · change f₃ (AdjoinRoot.of p₃ (AdjoinRoot.root p₂)) = s
    exact (AdjoinRoot.liftAlgHom_of p₃ f₂ t h₃ _).trans
      (AdjoinRoot.liftAlgHom_root p₂ f₁ s h₂)
  · exact AdjoinRoot.liftAlgHom_root p₃ f₂ t h₃

/-- A labelled split cubic with its three square roots evaluates the actual
finite étale level-four algebra. -/
theorem exists_ellipticLevelFourRoots_eval (a b : R) (u v w r s t : S)
    (h₀ : u + v + w = 0)
    (ha : algebraMap R S a = u * v + u * w + v * w)
    (hb : algebraMap R S b = -(u * v * w))
    (hr : r ^ 2 = u - v) (hs : s ^ 2 = u - w) (ht : t ^ 2 = v - w) :
    let x := ellipticOrderedRootFirst a b
    let y := ellipticOrderedRootSecond a b
    let z := ellipticOrderedRootThird a b
    ∃ f : EllipticLevelFourRoots a b →ₐ[R] S,
      f (ellipticFirstDifferenceSqrt (x - y) (x - z) (y - z)) = r ∧
        f (ellipticSecondDifferenceSqrt (x - y) (x - z) (y - z)) = s ∧
        f (ellipticThirdDifferenceSqrt (x - y) (x - z) (y - z)) = t := by
  dsimp only
  obtain ⟨φ, hu, hv, hw⟩ := exists_ellipticOrderedRoots_eval a b u v w h₀ ha hb
  let R' := EllipticOrderedRoots a b
  let x := ellipticOrderedRootFirst a b
  let y := ellipticOrderedRootSecond a b
  let z := ellipticOrderedRootThird a b
  letI : Algebra R' S := φ.toAlgebra
  letI : IsScalarTower R R' S := IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  have hr' : r ^ 2 = algebraMap R' S (x - y) := by
    change r ^ 2 = φ (x - y)
    rw [map_sub, hu, hv, hr]
  have hs' : s ^ 2 = algebraMap R' S (x - z) := by
    change s ^ 2 = φ (x - z)
    rw [map_sub, hu, hw, hs]
  have ht' : t ^ 2 = algebraMap R' S (y - z) := by
    change t ^ 2 = φ (y - z)
    rw [map_sub, hv, hw, ht]
  let f := ellipticDifferenceRootsEval (x - y) (x - z) (y - z) r s t hr' hs' ht'
  exact ⟨f.restrictScalars R, ellipticDifferenceRootsEval_generators _ _ _ _ _ _ hr' hs' ht'⟩

end Bertrand325
