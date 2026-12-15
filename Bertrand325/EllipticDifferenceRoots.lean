module

public import Bertrand325.KummerFiniteEtale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial

section SquareRoots

variable {R : Type} [CommRing R]

/-- The algebra adjoining a square root of the first difference. -/
abbrev EllipticFirstDifferenceRoot (a : R) :=
  AdjoinRoot (X ^ 2 - C a)

/-- The algebra adjoining square roots of the first two differences. -/
abbrev EllipticSecondDifferenceRoot (a b : R) :=
  AdjoinRoot (X ^ 2 - C (algebraMap R (EllipticFirstDifferenceRoot a) b))

/-- The algebra adjoining square roots of all three ordered root
differences. -/
abbrev EllipticDifferenceRoots (a b c : R) :=
  AdjoinRoot (X ^ 2 - C (algebraMap R (EllipticSecondDifferenceRoot a b) c))

private theorem elliptic_square_root_finiteEtale (a : R)
    (h₂ : IsUnit (2 : R)) (ha : IsUnit a) :
    Module.Finite R (AdjoinRoot (X ^ 2 - C a)) ∧
      Algebra.Etale R (AdjoinRoot (X ^ 2 - C a)) := by
  have hsep : (X ^ 2 - C (ha.unit : R)).Separable :=
    separable_X_pow_sub_C_unit ha.unit h₂
  rw [ha.unit_spec] at hsep
  exact adjoinRoot_finiteEtale (monic_X_pow_sub_C a (by decide : (2 : ℕ) ≠ 0)) hsep

/-- The triple square-root cover is finite étale over the ordered-root base
when two and all three root differences are units. -/
theorem ellipticDifferenceRoots_finiteEtale (a b c : R)
    (h₂ : IsUnit (2 : R)) (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) :
    Module.Finite R (EllipticDifferenceRoots a b c) ∧
      Algebra.Etale R (EllipticDifferenceRoots a b c) := by
  let A := EllipticFirstDifferenceRoot a
  let B := EllipticSecondDifferenceRoot a b
  let D := EllipticDifferenceRoots a b c
  obtain ⟨haF, haE⟩ := elliptic_square_root_finiteEtale a h₂ ha
  obtain ⟨hbF, hbE⟩ := elliptic_square_root_finiteEtale (algebraMap R A b)
    (by simpa only [map_ofNat] using h₂.map (algebraMap R A))
    (hb.map (algebraMap R A))
  obtain ⟨hcF, hcE⟩ := elliptic_square_root_finiteEtale (algebraMap R B c)
    (by simpa only [map_ofNat] using h₂.map (algebraMap R B))
    (hc.map (algebraMap R B))
  letI : Module.Finite R A := haF
  letI : Algebra.Etale R A := haE
  letI : Module.Finite A B := hbF
  letI : Algebra.Etale A B := hbE
  letI : Module.Finite B D := hcF
  letI : Algebra.Etale B D := hcE
  letI : Module.Finite R B := Module.Finite.trans A B
  letI : Algebra.Etale R B := Algebra.Etale.comp R A B
  exact ⟨Module.Finite.trans B D, Algebra.Etale.comp R B D⟩

/-- Inverting the short cubic discriminant makes all three differences of
its ordered roots units. -/
theorem ellipticRootDifferences_areUnits {a b u v w : R}
    (hsum : u + v + w = 0) (ha : a = u * v + u * w + v * w)
    (hb : b = -(u * v * w)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    IsUnit (u - v) ∧ IsUnit (u - w) ∧ IsUnit (v - w) := by
  let d := (u - v) * (u - w) * (v - w)
  have hw : w = -(u + v) := by linear_combination hsum
  have hd : d ^ 2 = -(4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [d, ha, hb, hw]
    ring
  have hd' : IsUnit (d * d) := by
    rw [← pow_two, hd]
    exact hD.neg
  have hprod : IsUnit d := ((Commute.all _ _).isUnit_mul_iff.mp hd').1
  obtain ⟨h12, h3⟩ := (Commute.all _ _).isUnit_mul_iff.mp
    (show IsUnit ((u - v) * (u - w) * (v - w)) from hprod)
  obtain ⟨h1, h2⟩ := (Commute.all _ _).isUnit_mul_iff.mp h12
  exact ⟨h1, h2, h3⟩

/-- The square-root cover is finite étale on the discriminant-open ordered
root locus. -/
theorem ellipticDifferenceRoots_finiteEtale_of_discriminant {a b u v w : R}
    (h₂ : IsUnit (2 : R)) (hsum : u + v + w = 0)
    (ha : a = u * v + u * w + v * w) (hb : b = -(u * v * w))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    Module.Finite R (EllipticDifferenceRoots (u - v) (u - w) (v - w)) ∧
      Algebra.Etale R (EllipticDifferenceRoots (u - v) (u - w) (v - w)) := by
  obtain ⟨h₁, h₂', h₃⟩ := ellipticRootDifferences_areUnits hsum ha hb hD
  exact ellipticDifferenceRoots_finiteEtale _ _ _ h₂ h₁ h₂' h₃

/-- The first labelled square root on the final cover. -/
def ellipticFirstDifferenceSqrt (a b c : R) : EllipticDifferenceRoots a b c :=
  algebraMap (EllipticFirstDifferenceRoot a) (EllipticDifferenceRoots a b c)
    (AdjoinRoot.root (X ^ 2 - C a))

/-- The second labelled square root on the final cover. -/
def ellipticSecondDifferenceSqrt (a b c : R) : EllipticDifferenceRoots a b c :=
  algebraMap (EllipticSecondDifferenceRoot a b) (EllipticDifferenceRoots a b c)
    (AdjoinRoot.root (X ^ 2 - C (algebraMap R (EllipticFirstDifferenceRoot a) b)))

/-- The third labelled square root on the final cover. -/
def ellipticThirdDifferenceSqrt (a b c : R) : EllipticDifferenceRoots a b c :=
  AdjoinRoot.root (X ^ 2 - C (algebraMap R (EllipticSecondDifferenceRoot a b) c))

private theorem adjoinRoot_X_sq_sub_C_sq (a : R) :
    AdjoinRoot.root (X ^ 2 - C a) ^ 2 =
      algebraMap R (AdjoinRoot (X ^ 2 - C a)) a := by
  let p : R[X] := X ^ 2 - C a
  change AdjoinRoot.mk p X ^ 2 = AdjoinRoot.mk p (C a)
  apply sub_eq_zero.mp
  rw [← map_pow, ← map_sub]
  exact AdjoinRoot.mk_self

theorem ellipticFirstDifferenceSqrt_sq (a b c : R) :
    ellipticFirstDifferenceSqrt a b c ^ 2 = algebraMap R (EllipticDifferenceRoots a b c) a := by
  rw [ellipticFirstDifferenceSqrt, ← map_pow, adjoinRoot_X_sq_sub_C_sq]
  exact (IsScalarTower.algebraMap_apply R (EllipticFirstDifferenceRoot a)
    (EllipticDifferenceRoots a b c) a).symm

theorem ellipticSecondDifferenceSqrt_sq (a b c : R) :
    ellipticSecondDifferenceSqrt a b c ^ 2 = algebraMap R (EllipticDifferenceRoots a b c) b := by
  rw [ellipticSecondDifferenceSqrt, ← map_pow, adjoinRoot_X_sq_sub_C_sq]
  rw [← IsScalarTower.algebraMap_apply R (EllipticFirstDifferenceRoot a)
    (EllipticSecondDifferenceRoot a b)]
  exact (IsScalarTower.algebraMap_apply R (EllipticSecondDifferenceRoot a b)
    (EllipticDifferenceRoots a b c) b).symm

theorem ellipticThirdDifferenceSqrt_sq (a b c : R) :
    ellipticThirdDifferenceSqrt a b c ^ 2 = algebraMap R (EllipticDifferenceRoots a b c) c := by
  rw [ellipticThirdDifferenceSqrt, adjoinRoot_X_sq_sub_C_sq]
  exact (IsScalarTower.algebraMap_apply R (EllipticSecondDifferenceRoot a b)
    (EllipticDifferenceRoots a b c) c).symm

/-- A choice of the three labelled square roots gives an actual point of
the finite étale algebra. -/
def ellipticDifferenceRootsEval {S : Type} [CommRing S] [Algebra R S]
    (a b c : R) (r s t : S)
    (hr : r ^ 2 = algebraMap R S a) (hs : s ^ 2 = algebraMap R S b)
    (ht : t ^ 2 = algebraMap R S c) :
    EllipticDifferenceRoots a b c →ₐ[R] S := by
  let liftSquare {A : Type} [CommRing A] [Algebra R A] (e : A →ₐ[R] S)
      (d : A) (q : S) (hq : q ^ 2 = e d) : AdjoinRoot (X ^ 2 - C d) →ₐ[R] S :=
    AdjoinRoot.liftAlgHom _ e q (by
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hq]
      exact sub_self _)
  let A := EllipticFirstDifferenceRoot a
  let B := EllipticSecondDifferenceRoot a b
  let f₁ : A →ₐ[R] S := liftSquare (Algebra.ofId R S) a r hr
  let f₂ : B →ₐ[R] S := liftSquare f₁ (algebraMap R A b) s
    (hs.trans (f₁.commutes b).symm)
  exact liftSquare f₂ (algebraMap R B c) t (ht.trans (f₂.commutes c).symm)

end SquareRoots

end Bertrand325
