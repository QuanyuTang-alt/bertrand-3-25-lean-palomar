module

public import Bertrand325.WeierstrassStraightLoopReadout
public import Bertrand325.WeierstrassBettiWinding

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

private theorem loopValue_eq_of_pointwise {Y : Type} [TopologicalSpace Y]
    {x y : Y} (γ : Path x x) (δ : Path y y)
    (h : ∀ u, γ u = δ u) (v : cohom ℚ Y 1) :
    loopValue γ v = loopValue δ v := by
  have e : x = y := γ.source.symm.trans ((h 0).trans δ.source)
  subst y
  have he : γ = δ := by ext u; exact h u
  rw [he]

variable {S : Scheme.{0}} {T : Type} [TopologicalSpace T]

/-- The actual calibrated affine loops have fixed projected cycles in
the moving punctured torus. Their dual Betti basis is therefore flat. -/
theorem probeDualStraightLoopBasis_flat (X : SFT S) (b : C(T, S.pt ℂ))
    (e : (SFT.anProbe b).obj X ≃ₜ T × PuncturedUnitTorus)
    (he : ∀ u, (e u).1 = u.val.2) (t₀ : T)
    (c : ∀ t : T, Basis (Fin 2) ℚ ((Cell.single X).HB (b t) ℚ 1))
    (ℓ : ∀ t, Fin 2 → (x : ((SFT.anFunctor (b t)).obj X)) × Path x x)
    (hd : ∀ t i j, cellLoopEvaluation X (b t) (ℓ t i).2 ℚ (c t j) =
      if i = j then 1 else 0)
    (h : ∀ t i u, (probeFibreHomeomorph X b e he t ((ℓ t i).2 u)).val =
      realTorusQuotient (torusStraightLift i u)) :
    ∀ j, ∃ z : (Cell.single X).probeB b ℚ 1, ∀ t,
      (Cell.single X).evB ℚ 1 b t rfl z = c t j := by
  intro j
  apply probeDualLoopBasis_flat X b e he t₀ c ℓ hd ?_ j
  intro t i v
  apply loopValue_eq_of_pointwise _ _ _ v
  intro u
  apply Subtype.ext
  exact (h t i u).trans (h t₀ i u).symm

end Bertrand325
