module

public import Bertrand325.KummerArithmetic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.StandardEtale

public noncomputable section

open Polynomial

namespace Bertrand325

/-- The root algebra of a monic separable polynomial is finite étale. -/
theorem adjoinRoot_finiteEtale {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.Monic) (hsep : f.Separable) :
    Module.Finite R (AdjoinRoot f) ∧ Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨b, c, h⟩ := (separable_def' f).mp hsep
  let P : StandardEtalePair R :=
    ⟨f, hf, 1, ⟨c, b, 0, by simpa only [pow_zero, mul_comm, add_comm] using h⟩⟩
  let A := AdjoinRoot f
  have hr : aeval (AdjoinRoot.root f) f = 0 := by
    change f.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = 0
    exact AdjoinRoot.eval₂_root f
  have hP : P.HasMap (AdjoinRoot.root f) :=
    ⟨hr, by change IsUnit (aeval (AdjoinRoot.root f) (1 : R[X])); simp⟩
  let forward : P.Ring →ₐ[R] A := P.lift (AdjoinRoot.root f) hP
  let backward : A →ₐ[R] P.Ring := AdjoinRoot.liftAlgHom f (Algebra.ofId R P.Ring) P.X (by
    change aeval P.X P.f = 0
    exact P.hasMap_X.1)
  have e : P.Ring ≃ₐ[R] A := .ofAlgHom forward backward
    (AdjoinRoot.algHom_ext (by
      change forward (backward (AdjoinRoot.root f)) = AdjoinRoot.root f
      rw [show backward (AdjoinRoot.root f) = P.X from AdjoinRoot.liftAlgHom_root ..]
      exact P.lift_X _ _))
    (P.hom_ext (by
      change backward (forward P.X) = P.X
      rw [show forward P.X = AdjoinRoot.root f from P.lift_X _ _]
      exact AdjoinRoot.liftAlgHom_root ..))
  exact ⟨hf.finite_adjoinRoot, Algebra.Etale.of_equiv e⟩

/-- The positive-level Kummer root algebra is finite étale over any base ring
on which the level and the endpoint parameter are units. -/
theorem kummerRootAlgebra_finiteEtale {R : Type*} [CommRing R] (a : Rˣ) {n : ℕ}
    (hn : n ≠ 0) (hunit : IsUnit (n : R)) :
    Module.Finite R (AdjoinRoot (X ^ n - C (a : R))) ∧
      Algebra.Etale R (AdjoinRoot (X ^ n - C (a : R))) :=
  adjoinRoot_finiteEtale (monic_X_pow_sub_C _ hn) (separable_X_pow_sub_C_unit a hunit)

/-- The specified analytic lift gives a complex point of the actual finite-level
Kummer algebra. -/
def kummerRootAlgebraEval {K : Type*} [Field K] [Algebra K ℂ] (a : Kˣ) (L : ℂ)
    {n : ℕ} (hn : n ≠ 0) (hL : Complex.exp L = algebraMap K ℂ (a : K)) :
    AdjoinRoot (X ^ n - C (a : K)) →ₐ[K] ℂ :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId K ℂ) (kummerRoot L n) (by
    change (X ^ n - C (a : K)).eval₂ (algebraMap K ℂ) (kummerRoot L n) = 0
    simp [kummerRoot_pow L hn, hL])

@[simp] theorem kummerRootAlgebraEval_root {K : Type*} [Field K] [Algebra K ℂ]
    (a : Kˣ) (L : ℂ) {n : ℕ} (hn : n ≠ 0) (hL : Complex.exp L = algebraMap K ℂ (a : K)) :
    kummerRootAlgebraEval a L hn hL (AdjoinRoot.root (X ^ n - C (a : K))) = kummerRoot L n :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

end Bertrand325
