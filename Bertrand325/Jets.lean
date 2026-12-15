module

public import Bertrand325.ModularJ
public import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open scoped UpperHalfPlane Topology
open UpperHalfPlane

/-- The Euler derivative in the nome variable. -/
def nomeDeriv (f : ℂ → ℂ) (q : ℂ) : ℂ := q * deriv f q

/-- The three indexed modular values of the revised manuscript. -/
def modularJet (q : ℂ) : Fin 3 → ℂ := ![J q, nomeDeriv J q, nomeDeriv (nomeDeriv J) q]

/-- Pullback along the exponential identifies the normalized upper-half-plane
operator with the Euler derivative in the nome, at any differentiability point. -/
theorem normalizedDeriv_pullback {f : ℂ → ℂ} (τ : ℍ)
    (hf : DifferentiableAt ℂ f (nome τ)) :
    Derivative.normalizedDerivOfComplex (f ∘ nome) τ = nomeDeriv f (nome τ) := by
  have hlin : HasDerivAt (fun z : ℂ => theta * z) theta (τ : ℂ) := by
    simpa using (hasDerivAt_id (τ : ℂ)).const_mul theta
  have hq : HasDerivAt (fun z : ℂ => Complex.exp (theta * z))
      (nome τ * theta) (τ : ℂ) := hlin.cexp
  have hcomp := hf.hasDerivAt.comp (τ : ℂ) hq
  have hloc : ((f ∘ nome) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      (f ∘ fun z : ℂ => Complex.exp (theta * z)) := by
    apply Filter.eventuallyEq_of_mem (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
    intro z hz
    simp [Function.comp_def, ofComplex_apply_of_im_pos hz, nome]
  have hder := (hcomp.congr_of_eventuallyEq hloc).deriv
  change theta⁻¹ * deriv ((f ∘ nome) ∘ ofComplex) (τ : ℂ) = _
  rw [hder, nomeDeriv]
  field_simp [theta_ne_zero]

/-- The modular invariant is holomorphic on its actual nome domain. -/
theorem differentiableAt_J {q : ℂ} (h₀ : q ≠ 0) (h₁ : ‖q‖ < 1) :
    DifferentiableAt ℂ J q := by
  obtain ⟨τ, hτ⟩ := exists_nome_lift h₀ h₁
  have hparam : Function.Periodic.qParam 1 (τ : ℂ) = q := by
    rw [← hτ]
    simp [nome, theta, Function.Periodic.qParam]
  have hd := SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ
    one_mem_strictPeriods_SL one_ne_zero
  change UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : ℍ → ℂ)
    (Function.Periodic.qParam 1 (τ : ℂ)) = ModularForm.discriminant τ at hd
  rw [hparam] at hd
  unfold J
  exact ((ModularFormClass.differentiableAt_cuspFunction ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL h₁).pow 3).div
    (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL h₁) (hd ▸ ModularForm.discriminant_ne_zero τ)

/-- The Euler derivative is holomorphic on the same punctured disc. -/
theorem differentiableAt_nomeDeriv_J {q : ℂ} (h₀ : q ≠ 0) (h₁ : ‖q‖ < 1) :
    DifferentiableAt ℂ (nomeDeriv J) q := by
  let S : Set ℂ := {z | ‖z‖ < 1} ∩ {0}ᶜ
  have hs : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter isClosed_singleton.isOpen_compl
  have hq : q ∈ S := ⟨h₁, h₀⟩
  have hj : DifferentiableOn ℂ J S := fun _ hz => (differentiableAt_J hz.2 hz.1).differentiableWithinAt
  have hg := ((differentiableOn_id : DifferentiableOn ℂ (fun z : ℂ => z) S).mul (hj.deriv hs))
  exact (hg q hq).differentiableAt (hs.mem_nhds hq)

/-- The corresponding statement for the first derivative of the modular invariant. -/
theorem normalizedDeriv_j (τ : ℍ) :
    Derivative.normalizedDerivOfComplex j τ = modularJet (nome τ) 1 := by
  have he : J ∘ nome = j := funext J_nome
  change Derivative.normalizedDerivOfComplex j τ = nomeDeriv J (nome τ)
  simpa only [he] using normalizedDeriv_pullback (f := J) τ
    (differentiableAt_J (nome_ne_zero τ) (norm_nome_lt_one τ))

/-- The second derivative follows by applying the same pullback to the Euler derivative. -/
theorem normalizedDeriv_j_second (τ : ℍ) :
    Derivative.normalizedDerivOfComplex (Derivative.normalizedDerivOfComplex j) τ =
      modularJet (nome τ) 2 := by
  have he : (nomeDeriv J) ∘ nome = Derivative.normalizedDerivOfComplex j := by
    funext w
    exact (normalizedDeriv_j w).symm
  change Derivative.normalizedDerivOfComplex (Derivative.normalizedDerivOfComplex j) τ =
    nomeDeriv (nomeDeriv J) (nome τ)
  simpa only [he] using normalizedDeriv_pullback (f := nomeDeriv J) τ
    (differentiableAt_nomeDeriv_J (nome_ne_zero τ) (norm_nome_lt_one τ))

end Bertrand325
