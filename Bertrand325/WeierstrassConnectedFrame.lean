module

public import Bertrand325.WeierstrassConnectedPeriods
public import OAI.NumberTheory.Transcendence.Geo.An.Separated

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Topology UpperHalfPlane Matrix MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- The complex point space of the cubic over a separated base is Hausdorff. -/
theorem cubic_t2Space {S : Scheme.{0}} [S.IsSeparated] (C : Cubic S) :
    T2Space (C.space.X.pt ℂ) := by
  letI : C.space.X.IsSeparated := ⟨by
    rw [← CategoryTheory.Limits.terminal.comp_from C.space.π]
    infer_instance⟩
  infer_instance

/-- Pointwise unimodularity of the first period column, with the checked
orientation at the anchor, gives its globally continuous period frame. -/
theorem exists_cubicPattern_of_continuousColumn {S : Scheme.{0}} (C : Cubic S)
    {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (b : C(T, S.pt ℂ)) (x y : C(T, ℂ))
    (hInt : ∀ t, ∃ (τ : ℍ) (w : ℂ), C.Pattern (b t) τ w ∧
      ∃ G : GL (Fin 2) ℤ,
        G.val.map (algebraMap ℤ ℂ) *ᵥ ![w * (τ : ℂ),w] = ![x t,y t])
    (t₀ : T) (h₀ : 0 < (x t₀ / y t₀).im) :
    ∃ τ : C(T, ℍ), (∀ t, x t = y t * (τ t : ℂ)) ∧ ∀ t, C.Pattern (b t) (τ t) (y t) := by
  have e (t : T) : y t ≠ 0 ∧ (x t / y t).im ≠ 0 := by
    obtain ⟨τ,w,h,G,hG⟩ := hInt t
    exact periodColumn_nonreal_of_integral τ h.ne G hG
  have hy t := (e t).1
  have hh := periodColumn_positive_of_continuous x y hy (fun t => (e t).2) t₀ h₀
  let τ : C(T, ℍ) := ⟨fun t => ⟨x t / y t,hh t⟩,
    UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (x.continuous.div y.continuous hy)⟩
  have hx (t : T) : x t = y t * (τ t : ℂ) := by
    change _ = y t * (x t / y t)
    rw [mul_comm, div_mul_cancel₀ _ (hy t)]
  refine ⟨τ,hx,fun t => ?_⟩
  obtain ⟨σ,v,h,G,hG⟩ := hInt t
  rw [hx t] at hG
  exact cubicPattern_of_integralPeriodColumn C (b t) h G hG

end Bertrand325
