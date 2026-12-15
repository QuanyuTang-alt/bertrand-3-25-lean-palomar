module

public import Bertrand325.WeierstrassGeometricMarking
public import Mathlib.LinearAlgebra.Matrix.Basis

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
variable {X : Cell (SchFT H.A)} {i : ℤ}

local notation "L" => H.seat.comp H.loc

/-- The relative matrix of two actual Betti frames stays constant on a
connected probe where both frames are evaluations of flat classes. -/
theorem geometricMarking_toMatrix_eq_of_flatProbe
    {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (hX : X.Stiff (SFT.anOver (Sp H.A)) (.id _))
    (m : Marking H n X i) (a : C(T, H.Mark))
    (c : ∀ t : T, Basis n ℚ (X.HB (L (a t)) ℚ i))
    (hc : ∀ j, ∃ z, ∀ t, X.evB ℚ i ((L).comp a) t rfl z = c t j)
    (t₀ t : T) : (c t).toMatrix (m.b (a t)) = (c t₀).toMatrix (m.b (a t₀)) := by
  let q : Path.Homotopic.Quotient t₀ t := .mk (PathConnectedSpace.somePath _ _)
  let r := q.map a
  let u : X.HB (L (a t₀)) ℚ i ≃ₗ[ℚ] X.HB (L (a t)) ℚ i := hX.tr ℚ i (r.map L)
  have hm (j : n) : u (m.b (a t₀) j) = m.b (a t) j :=
    geometricMarking_move hX m r j
  have hct (j : n) : u (c t₀ j) = c t j := by
    obtain ⟨z,hz⟩ := hc j
    rw [← hz t₀, ← hz t]
    change hX.tr ℚ i (r.map L) _ = _
    rw [Cell.Stiff.tr_map]
    exact (hX.comp L).tr_map_ev ℚ i a q z
  have e₁ : (c t₀).map u = c t := by
    ext j
    exact hct j
  have e₂ : (m.b (a t₀)).map u = m.b (a t) := by
    ext j
    exact hm j
  rw [← e₁, ← e₂]
  ext j k
  simp only [Basis.toMatrix_apply, Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-- Local calibrated frames need only be checked on compact paths,
which is exactly the domain of the continuous torus trivialization. -/
theorem geometricMarking_toMatrix_eq_of_pathwiseFlat
    {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (hX : X.Stiff (SFT.anOver (Sp H.A)) (.id _))
    (m : Marking H n X i) (a : C(T, H.Mark))
    (c : ∀ t : T, Basis n ℚ (X.HB (L (a t)) ℚ i))
    (hc : ∀ (p : C(unitInterval, T)) j, ∃ z,
      ∀ u, X.evB ℚ i ((L).comp (a.comp p)) u rfl z = c (p u) j)
    (t₀ t : T) : (c t).toMatrix (m.b (a t)) = (c t₀).toMatrix (m.b (a t₀)) := by
  letI := (Betti.Collapses.interval 0).contractibleSpace
  let p := PathConnectedSpace.somePath t₀ t
  have h₀ : p.toContinuousMap 0 = t₀ := p.source
  have h₁ : p.toContinuousMap 1 = t := p.target
  have h := geometricMarking_toMatrix_eq_of_flatProbe hX m (a.comp p.toContinuousMap)
    (fun u => c (p u)) (hc p.toContinuousMap) 0 1
  change (c (p.toContinuousMap 1)).toMatrix (m.b (a (p.toContinuousMap 1))) =
    (c (p.toContinuousMap 0)).toMatrix (m.b (a (p.toContinuousMap 0))) at h
  rwa [h₀,h₁] at h


end Bertrand325
