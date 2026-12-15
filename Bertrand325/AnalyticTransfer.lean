module

public import Bertrand325.ChainRule
public import Bertrand325.DerivativeTransfer
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial
open scoped Topology

/-- Evaluating a rational bivariate polynomial in a subfield stays in it. -/
theorem evalXY_mem (K : Subfield ℂ) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) (p : QXY) :
    evalXY x y p ∈ K := by
  let Xk : K := ⟨x, hx⟩
  let Yk : K := ⟨y, hy⟩
  have hmap : K.subtype.comp (Polynomial.aeval (R := ℚ) Xk).toRingHom =
      (Polynomial.aeval (R := ℚ) x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r; simp [Polynomial.aeval_C, Rat.cast_def]
    · simp [Xk]
  have h := (p.eval₂ (Polynomial.aeval Xk).toRingHom Yk).property
  change K.subtype (p.eval₂ (Polynomial.aeval Xk).toRingHom Yk) ∈ K at h
  rwa [Polynomial.hom_eval₂, hmap] at h

/-- Both derivatives of one analytic branch lie in a subfield containing the
base values and the two derivatives of the other branch. No differentiated
identities or nonvanishing partials are assumed. A rational parameter factor
can equivalently be included in the derivatives of the branches. -/
theorem derivative_transfer_of_local_identity {f g f₁ g₁ : ℂ → ℂ} {a u₂ v₂ : ℂ}
    {P : QXY} (hP : Irreducible P) (ht : Transcendental ℚ (f a))
    (hf : ∀ᶠ z in 𝓝 a, HasDerivAt f (f₁ z) z)
    (hg : ∀ᶠ z in 𝓝 a, HasDerivAt g (g₁ z) z)
    (hf₁ : HasDerivAt f₁ u₂ a) (hg₁ : HasDerivAt g₁ v₂ a)
    (hzero : (fun z => evalXY (f z) (g z) P) =ᶠ[𝓝 a] (fun _ => 0))
    (K : Subfield ℂ) (hx : f a ∈ K) (hy : g a ∈ K) (hx₁ : f₁ a ∈ K) (hx₂ : u₂ ∈ K) :
    g₁ a ∈ K ∧ v₂ ∈ K := by
  obtain ⟨h1,h2⟩ := equations_of_local_identity P hf hg hf₁ hg₁ hzero
  have hm := evalXY_mem K hx hy
  exact transfer_derivatives_into_field K (slope := 1) one_ne_zero
    (evalXY_derivative_ne_zero ht hP hzero.self_of_nhds)
    (hm _) (hm _) (hm _) (hm _) (hm _) hx₁ hx₂
    (by simpa using h1) (by simpa using h2)

end Bertrand325
