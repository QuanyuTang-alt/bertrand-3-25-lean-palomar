module

public import Bertrand325.WeierstrassCubicTrivialization
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry UpperHalfPlane Topology Matrix
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

private def levelFourLabelPoint (L : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin 2) : ℝ × ℝ :=
  ((L j 0 : ℝ) / 4, (L j 1 : ℝ) / 4)

private theorem latticeRealCoordinates_levelFourLabelPoint (τ : ℍ)
    (L : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin 2) :
    latticeRealCoordinates τ (levelFourLabelPoint L j) =
      ((L j 0 : ℂ) * (τ : ℂ) + (L j 1 : ℂ)) / 4 := by
  unfold latticeRealCoordinates levelFourLabelPoint
  push_cast
  ring

private theorem levelFourLabelPoint_torsion (L : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin 2) :
    (4 : ℕ) • realTorusQuotient (levelFourLabelPoint L j) = 0 := by
  have h : realTorusQuotient (4 • levelFourLabelPoint L j) =
      (4 : ℕ) • realTorusQuotient (levelFourLabelPoint L j) :=
    Prod.ext (AddCircle.coe_nsmul (p := (1 : ℝ))) (AddCircle.coe_nsmul (p := (1 : ℝ)))
  rw [← h, ← realTorusQuotient_zero, realTorusQuotient_eq_iff]
  refine ⟨L j 0,L j 1,?_⟩
  constructor <;> norm_num [levelFourLabelPoint, nsmul_eq_mul] <;> ring

variable {S : Scheme.{0}} (C : Cubic S) [T2Space (C.space.X.pt ℂ)]

/-- A section with local integer quarter-period labels has constant labels
over an actual continuous compact probe of oriented period frames. -/
theorem cubicLevelFourLabels_on_probe {T : Type} [TopologicalSpace T] [T2Space T]
    [CompactSpace T] [PreconnectedSpace T]
    (b : C(T, S.pt ℂ)) (τ : C(T, ℍ)) (w : C(T, ℂ))
    (h : ∀ t, C.Pattern (b t) (τ t) (w t))
    (s : Fin 2 → C(T, C.space.X.pt ℂ)) (hs : ∀ j t, C.space.π.pt (s j t) = b t)
    (hl : ∀ t, ∃ L : Matrix (Fin 2) (Fin 2) ℤ, ∀ j,
      s j t = C.e (b t) (w t * ((L j 0 : ℂ) * (τ t : ℂ) + (L j 1 : ℂ)) / 4))
    (t₀ t : T) (L : Matrix (Fin 2) (Fin 2) ℤ)
    (h₀ : ∀ j, s j t₀ = C.e (b t₀) (w t₀ * ((L j 0 : ℂ) * (τ t₀ : ℂ) + (L j 1 : ℂ)) / 4)) :
    ∀ j, s j t = C.e (b t) (w t * ((L j 0 : ℂ) * (τ t : ℂ) + (L j 1 : ℂ)) / 4) := by
  obtain ⟨e,he⟩ := exists_cubicProbeTrivialization C b τ w h
  let geom (j : Fin 2) (u : T) : {p : T × C.space.X.pt ℂ // C.space.π.pt p.2 = b p.1} :=
    ⟨(u,s j u),hs j u⟩
  let q (j : Fin 2) : C(T, UnitAddCircle × UnitAddCircle) :=
    ⟨fun u => (e.symm (geom j u)).2,
      (e.symm.continuous.comp ((continuous_id.prodMk (s j).continuous).subtype_mk _)).snd⟩
  have hc (j : Fin 2) (u : T) (A : Matrix (Fin 2) (Fin 2) ℤ)
      (hu : s j u = C.e (b u) (w u * ((A j 0 : ℂ) * (τ u : ℂ) + (A j 1 : ℂ)) / 4)) :
      (u,realTorusQuotient (levelFourLabelPoint A j)) = e.symm (geom j u) := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [he,latticeRealCoordinates_levelFourLabelPoint,← mul_div_assoc]
    exact congrArg (Prod.mk u) hu.symm
  have ht (j : Fin 2) (u : T) : (4 : ℕ) • q j u = 0 := by
    obtain ⟨A,hA⟩ := hl u
    have e' := congrArg Prod.snd (hc j u A (hA j))
    change realTorusQuotient (levelFourLabelPoint A j) = q j u at e'
    rw [← e']
    exact levelFourLabelPoint_torsion A j
  intro j
  have hq := torusTorsionSection_eq 4 (by decide) (q j) (ht j) t t₀
  have hL := congrArg Prod.snd (hc j t₀ L (h₀ j))
  change realTorusQuotient (levelFourLabelPoint L j) = q j t₀ at hL
  have hfirst : (e.symm (geom j t)).1 = t := by
    obtain ⟨A,hA⟩ := hl t
    exact (congrArg Prod.fst (hc j t A (hA j))).symm
  have hpair : e.symm (geom j t) = (t,realTorusQuotient (levelFourLabelPoint L j)) :=
    Prod.ext hfirst (hq.trans hL.symm)
  have result := congrArg (fun u => u.val.2) (congrArg e hpair)
  rw [e.apply_symm_apply] at result
  change s j t = (e (t,realTorusQuotient (levelFourLabelPoint L j))).val.2 at result
  rw [he,latticeRealCoordinates_levelFourLabelPoint,← mul_div_assoc] at result
  exact result

/-- Continuous sections labelled in the oriented period frame at every
point have common level-four coordinates on the whole marking space. -/
theorem cubicLevelFourLabels_global {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (b : C(T, S.pt ℂ)) (τ : C(T, ℍ)) (w : C(T, ℂ))
    (h : ∀ t, C.Pattern (b t) (τ t) (w t))
    (s : Fin 2 → C(T, C.space.X.pt ℂ)) (hs : ∀ j t, C.space.π.pt (s j t) = b t)
    (hl : ∀ t, ∃ L : Matrix (Fin 2) (Fin 2) ℤ, IsUnit (L.map (Int.castRingHom (ZMod 4))) ∧
      ∀ j, s j t = C.e (b t) (w t * ((L j 0 : ℂ) * (τ t : ℂ) + (L j 1 : ℂ)) / 4))
    (t₀ : T) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℤ, IsUnit (L.map (Int.castRingHom (ZMod 4))) ∧
      ∀ t j, s j t = C.e (b t) (w t * ((L j 0 : ℂ) * (τ t : ℂ) + (L j 1 : ℂ)) / 4) := by
  obtain ⟨L,hL,h₀⟩ := hl t₀
  refine ⟨L,hL,fun t => ?_⟩
  let γ := PathConnectedSpace.somePath t₀ t
  have hsγ : ∀ j u, C.space.π.pt (((s j).comp γ.toContinuousMap) u) =
      (b.comp γ.toContinuousMap) u := fun j u => hs j (γ u)
  have hx : ∀ u, ∃ A : Matrix (Fin 2) (Fin 2) ℤ, ∀ j,
      ((s j).comp γ.toContinuousMap) u = C.e ((b.comp γ.toContinuousMap) u)
        ((w.comp γ.toContinuousMap) u *
          ((A j 0 : ℂ) * ((τ.comp γ.toContinuousMap) u : ℂ) + (A j 1 : ℂ)) / 4) := by
    intro u
    obtain ⟨A,_,hA⟩ := hl (γ u)
    exact ⟨A,hA⟩
  have hPath := cubicLevelFourLabels_on_probe C (b.comp γ.toContinuousMap)
    (τ.comp γ.toContinuousMap) (w.comp γ.toContinuousMap) (fun u => h (γ u))
    (fun j => (s j).comp γ.toContinuousMap) hsγ hx 0 1 L
  have hInit (j : Fin 2) :
      s j (γ 0) = C.e (b (γ 0)) (w (γ 0) * ((L j 0 : ℂ) * (τ (γ 0) : ℂ) + (L j 1 : ℂ)) / 4) := by
    rw [γ.source]
    exact h₀ j
  have hEnd : γ.toContinuousMap 1 = t := γ.target
  simpa only [ContinuousMap.comp_apply,hEnd] using hPath hInit

end Bertrand325
