module

public import Bertrand325.AffineIndependentPeriodColumns
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups

namespace Bertrand325

variable [Geo.Mixed] {k : Type} [Field k] (σ : k →+* ℂ)
  {A U : SchFT k} [Smooth A.π] [IsProjective A.π]
  (f : Cell.single U ⟶ Cell.single A)
  (r : (Cell.single U).Frames σ 1 (Fin 2)) (τ : UpperHalfPlane)

local notation "P" => Cell.single A
local notation "V" => Cell.single U
local notation "aB" => Cell.pullB (Sp.pt σ) ℂ 1 f
local notation "aD" => Cell.pullD 1 f
local notation "vτ" => (![1, (τ : ℂ)] : Fin 2 → ℂ)

/-- Transfer the weight and invariant differential from a smooth projective
curve. The two independent vectors in the range are the first genuine period
column and its conjugate. -/
theorem affineHodge_filtrations_of_scaled_projective_invariant
    {c : ℂ} (hc₀ : c ≠ 0)
    (hper : (r.period⁻¹).val *ᵥ (Pi.single 0 1) = c • vτ)
    (ω : (P).HD 1) (hω : ω ∈ (P).FD 1 1)
    (ha : aD ω = r.d 0) :
    (∀ w, (((V).W σ ℂ 1 w).comap r.B) = if w < 1 then ⊥ else ⊤) ∧ (((V).F σ 1 1).comap r.B) = ℂ ∙ vτ := by
  letI : Cell.Frames.PeriodBC := ⟨fun X s i => Cell.isBC_period X s i⟩
  have hbar (v : Fin 2 → ℂ) : (V).barB σ 1 (r.B v) = r.B (star v) := by
    simp only [Cell.Frames.B_apply, map_sum, map_smulₛₗ, Cell.Frames.bc, Cell.barB_castB]
    rfl
  have hv₀ : c • r.B vτ = (V).period σ 1 (r.d 0) := by
    rw [← map_smul, ← hper, r.B_period_inv, r.D_single, Cell.Frames.dc]
  have hv : r.B vτ = c⁻¹ • (V).period σ 1 (r.d 0) := by
    rw [← hv₀, inv_smul_smul₀ hc₀]
  let S := (LinearMap.range aB).comap r.B
  have h : vτ ∈ S := by
    change r.B vτ ∈ LinearMap.range aB
    refine ⟨c⁻¹ • (P).period σ 1 ω, ?_⟩
    rw [map_smul, ← Cell.period_pullD, ha, hv]
  have hstar : star vτ = ![1, star (τ : ℂ)] := by
    funext j
    fin_cases j <;> simp
  have hc : ![1, star (τ : ℂ)] ∈ S := by
    rw [← hstar]
    change r.B (star vτ) ∈ LinearMap.range aB
    rw [← hbar]
    obtain ⟨u, hu⟩ := h
    rw [← hu]
    exact ⟨(P).barB σ 1 u, (Cell.coeffB_pullB (Sp.pt σ) 1 f (starRingEnd ℂ) u).symm⟩
  have hS : S = ⊤ := eq_top_of_invperiod_conj_mem τ h hc
  have hs : Function.Surjective aB := by
    intro x
    obtain ⟨u,rfl⟩ := r.bijective_B.surjective x
    have hm : u ∈ S := by rw [hS]; trivial
    exact hm
  have ht : LinearMap.range aB = ⊤ := LinearMap.range_eq_top.mpr hs
  have hstrict := Cell.mapsHodge_pullB σ 1 f
  have hW (w : ℤ) : (((V).W σ ℂ 1 w).comap r.B) = if w < 1 then ⊥ else ⊤ := by
    have hwmap := hstrict.map_W w
    rw [ht, top_inf_eq] at hwmap
    split_ifs with hw
    · rw [← hwmap, Cell.projective_W_bot σ ℂ A hw, Submodule.map_bot, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr r.bijective_B.injective
    · rw [← hwmap, Cell.projective_W_top σ ℂ A (le_of_not_gt hw), Submodule.map_top, ht,
        Submodule.comap_top]
  have hf : vτ ∈ (((V).F σ 1 1).comap r.B) := by
    rw [Submodule.mem_comap, hv, ← ha]
    exact Submodule.smul_mem _ _ ((V).period_mem_F σ 1 (Cell.pullD_mem_FD f hω))
  have hcf : ![1, star (τ : ℂ)] ∈ (((V).barF σ 1 1).comap r.B) := by
    rw [← hstar, Submodule.mem_comap, Cell.mem_barF, hbar, star_star]
    exact hf
  have hd : Disjoint (((V).F σ 1 1).comap r.B) (((V).barF σ 1 1).comap r.B) := by
    apply disjoint_iff_inf_le.mpr
    have ho := ((V).isOpposed σ 1).comap_bijective r.bijective_B
    have hd := ho.disjoint 1 1 1 (by norm_num)
    simpa [hW] using hd
  exact ⟨hW, eq_span_invperiod_of_disjoint τ hf hcf hd⟩

/-- The full weight and Hodge filtrations of the affine curve in the calibrated
cohomological frame. The filtration below zero is exhaustive, and in degree
greater than one it vanishes because this is a single cell. -/
theorem affineHodge_all_filtrations_of_scaled_projective_invariant
    {c : ℂ} (hc₀ : c ≠ 0)
    (hper : (r.period⁻¹).val *ᵥ (Pi.single 0 1) = c • vτ)
    (ω : (P).HD 1) (hω : ω ∈ (P).FD 1 1) (ha : aD ω = r.d 0) :
    (∀ w, (((V).W σ ℂ 1 w).comap r.B) = if w < 1 then ⊥ else ⊤) ∧
    (∀ p, ((V).F σ 1 p).comap r.B =
      if p ≤ 0 then ⊤ else if p = 1 then ℂ ∙ vτ else ⊥) := by
  obtain ⟨hw, hf⟩ := affineHodge_filtrations_of_scaled_projective_invariant σ f r τ hc₀ hper ω hω ha
  refine ⟨hw, fun p => ?_⟩
  split_ifs with h₀ h₁
  · rw [(V).F_eq_top σ 1 h₀, Submodule.comap_top]
  · subst p
    exact hf
  · have hp : 1 < p := by omega
    rw [(V).F_eq_bot_of_lt σ 1 (fun a => by simpa using hp), Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr r.bijective_B.injective

/-- The specialization to the nome period lattice, whose first period is one. -/
theorem affineHodge_filtrations_of_projective_invariant
    (hper : (r.period⁻¹).val *ᵥ (Pi.single 0 1) = vτ)
    (ω : (P).HD 1) (hω : ω ∈ (P).FD 1 1)
    (ha : aD ω = r.d 0) :
    (∀ w, (((V).W σ ℂ 1 w).comap r.B) = if w < 1 then ⊥ else ⊤) ∧
    (((V).F σ 1 1).comap r.B) = ℂ ∙ vτ :=
  affineHodge_filtrations_of_scaled_projective_invariant σ f r τ one_ne_zero
    (by simpa only [one_smul] using hper) ω hω ha

theorem affineHodge_all_filtrations_of_projective_invariant
    (hper : (r.period⁻¹).val *ᵥ (Pi.single 0 1) = vτ)
    (ω : (P).HD 1) (hω : ω ∈ (P).FD 1 1) (ha : aD ω = r.d 0) :
    (∀ w, (((V).W σ ℂ 1 w).comap r.B) = if w < 1 then ⊥ else ⊤) ∧
    (∀ p, ((V).F σ 1 p).comap r.B =
      if p ≤ 0 then ⊤ else if p = 1 then ℂ ∙ vτ else ⊥) :=
  affineHodge_all_filtrations_of_scaled_projective_invariant σ f r τ one_ne_zero
    (by simpa only [one_smul] using hper) ω hω ha

end Bertrand325

#print axioms Bertrand325.affineHodge_filtrations_of_projective_invariant

#print axioms Bertrand325.affineHodge_all_filtrations_of_projective_invariant

#print axioms Bertrand325.affineHodge_all_filtrations_of_scaled_projective_invariant
