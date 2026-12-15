module

public import Bertrand325.ComparisonFiniteCover
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial

variable {F : Type} [Field F] [Algebra F ℂ]

/-- A labelled two-torsion abscissa is integral over the field of
coefficients of the short Weierstrass cubic. -/
theorem ellipticLevelRoot_isIntegral (a b : F) (e : ℂ)
    (he : e ^ 3 + algebraMap F ℂ a * e + algebraMap F ℂ b = 0) :
    IsIntegral F e := by
  let P : F[X] := X ^ 3 + C a * X + C b
  refine ⟨P, ?_, ?_⟩
  · have hlow : (C a * X + C b : F[X]).natDegree < 3 := by
      have h₁ : (C a * X : F[X]).natDegree ≤ 1 := by
        simpa only [natDegree_C, natDegree_X, zero_add] using
          (natDegree_mul_le (p := C a) (q := X))
      exact lt_of_le_of_lt (natDegree_add_le_of_degree_le h₁ (by simp)) (by decide)
    have hd : (C a * X + C b : F[X]).degree < 3 :=
      lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hlow)
    simpa only [P, add_assoc] using monic_X_pow_add hd
  · change P.eval₂ (algebraMap F ℂ) e = 0
    simpa only [P, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] using he

/-- Every labelled square root of a difference and the two regular level
parameters are algebraic over the specialized coefficient field. -/
theorem ellipticLevelParameters_isAlgebraic (a b : F)
    (u v w x y z I : ℂ) (hI : IsIntegral F I)
    (hRoots : ∀ e ∈ ({u, v, w} : Set ℂ),
      e ^ 3 + algebraMap F ℂ a * e + algebraMap F ℂ b = 0)
    (hx : x ^ 2 = u - v) (hy : y ^ 2 = u - w) (hz : z ^ 2 = v - w) :
    IsAlgebraic F (x + I * z) ∧ IsAlgebraic F (y / (x + I * z)) := by
  have hu := ellipticLevelRoot_isIntegral a b u (hRoots u (by simp))
  have hv := ellipticLevelRoot_isIntegral a b v (hRoots v (by simp))
  have hw := ellipticLevelRoot_isIntegral a b w (hRoots w (by simp))
  have hx' : IsIntegral F x := (IsIntegral.pow_iff (R := F) (by decide : 0 < 2)).mp
    (hx.symm ▸ hu.sub hv)
  have hy' : IsIntegral F y := (IsIntegral.pow_iff (R := F) (by decide : 0 < 2)).mp
    (hy.symm ▸ hu.sub hw)
  have hz' : IsIntegral F z := (IsIntegral.pow_iff (R := F) (by decide : 0 < 2)).mp
    (hz.symm ▸ hv.sub hw)
  have ht := hx'.add (hI.mul hz')
  refine ⟨ht.isAlgebraic, ?_⟩
  simpa only [div_eq_mul_inv] using (hy'.mul ht.inv).isAlgebraic

/-- A fixed short cubic has only finitely many possible labelled square
roots of differences of its roots. -/
theorem ellipticLevelSqrtValues_finite (P : ℂ[X]) (hP : P ≠ 0) :
    {s : ℂ | ∃ u v : ℂ, P.IsRoot u ∧ P.IsRoot v ∧ s ^ 2 = u - v}.Finite := by
  let U := {u : ℂ | P.IsRoot u}
  let V (u v : ℂ) := {s : ℂ | s ^ 2 = u - v}
  have hU : U.Finite := Polynomial.finite_setOfPred_isRoot hP
  have hV (u v : ℂ) : (V u v).Finite := by
    let Q : ℂ[X] := X ^ 2 - C (u - v)
    have hQ : Q ≠ 0 := (monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)).ne_zero
    simpa only [V, Q, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C,
      sub_eq_zero] using Polynomial.finite_setOfPred_isRoot hQ
  have h := hU.biUnion (fun u _ => hU.biUnion (fun v _ => hV u v))
  refine h.subset ?_
  rintro _ ⟨u, v, hu, hv, he⟩
  exact Set.mem_iUnion₂.mpr ⟨u, hu, Set.mem_iUnion₂.mpr ⟨v, hv, he⟩⟩

end Bertrand325
