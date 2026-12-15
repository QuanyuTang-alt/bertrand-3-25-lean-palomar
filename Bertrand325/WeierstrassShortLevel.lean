module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Short
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Unif
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry UpperHalfPlane Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Modularity.EC
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Coordinates of the positive periods, in the order of the affine
de Rham calibration. -/
def shortLevelInPeriodOrder (τ : ℍ) : (Fin 2 → ZMod 4) →+ (Short τ).Pt :=
  (shortLevel τ 4).comp {
    toFun := fun x => ![-x 1, x 0]
    map_zero' := by ext i; fin_cases i <;> simp
    map_add' := by intro a b; ext i; fin_cases i <;> simp [add_comm] }

theorem shortLevelInPeriodOrder_intCast (τ : ℍ) (a : Fin 2 → ℤ) :
    shortLevelInPeriodOrder τ (fun i => a i) =
      unif τ (((τ : ℂ) * a 0 + a 1) / 4) := by
  let x : Fin 2 → ℤ := ![-a 1, a 0]
  change shortLevel τ 4 ![-(a 1 : ZMod 4), (a 0 : ZMod 4)] = _
  rw [show (![-(a 1 : ZMod 4), (a 0 : ZMod 4)] : Fin 2 → ZMod 4) =
      (fun i => (x i : ZMod 4)) by funext i; fin_cases i <;> simp [x],
    shortLevel_apply]
  simp [x]

theorem shortLevelInPeriodOrder_surj (τ : ℍ) (P : (Short τ).Pt) (h : (4 : ℕ) • P = 0) :
    ∃ a, shortLevelInPeriodOrder τ a = P := by
  obtain ⟨a, ha⟩ := shortLevel_surj τ 4 P h
  refine ⟨![a 1, -a 0], ?_⟩
  rw [← ha]
  change shortLevel τ 4 ![-(-a 0), a 1] = shortLevel τ 4 a
  congr 1
  funext i
  fin_cases i <;> simp

/-- Two rows representing independent four-torsion points form an
invertible matrix modulo four. -/
theorem levelFourRows_isUnit {G : Type} [AddCommGroup G]
    (f : (Fin 2 → ZMod 4) →+ G) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (h : ∀ m n : ℤ,
      m • f ((A.map (Int.castRingHom (ZMod 4))).row 0) +
        n • f ((A.map (Int.castRingHom (ZMod 4))).row 1) = 0 →
        (4 : ℤ) ∣ m ∧ (4 : ℤ) ∣ n) :
    IsUnit (A.map (Int.castRingHom (ZMod 4))) := by
  rw [← Matrix.linearIndependent_row_iff_isUnit, Fintype.linearIndependent_iff]
  intro x hx j
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (x 0)
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (x 1)
  rw [Fin.sum_univ_two, ← hm, ← hn, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul] at hx
  have hf := congrArg f hx
  rw [map_add, map_zsmul, map_zsmul, map_zero] at hf
  obtain ⟨h₀,h₁⟩ := h m n hf
  fin_cases j
  · change x 0 = 0
    rw [← hm]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m 4).mpr h₀
  · change x 1 = 0
    rw [← hn]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 4).mpr h₁

/-- Identify the short Weierstrass uniformization with the actual
projective scheme uniformization by the two faithful affine coordinates. -/
theorem cubicPoint_eq_scaledUniformization_of_shortPoint {S : Scheme.{0}}
    (C : MixedTate.Elliptic.Cubic S) (b : S.pt ℂ) (p : C.space.X.pt ℂ)
    {τ : ℍ} {w z x y : ℂ} (h : C.Pattern b τ w)
    (hp : C.space.π.pt p = b) (ha : p.support ∈ C.aff)
    (hx : p.eval C.x = x) (hy : p.eval C.y = 2*y)
    (he : (Short τ).toAffine.Equation (w^2*x) (w^3*y))
    (hz : unif τ z = (Short τ).aff (w^2*x) (w^3*y) he) :
    p = C.e b (w*z) := by
  have hn : z ∉ lat τ := by
    intro hl
    exact (Short τ).aff_ne_zero _ _ he (hz.symm.trans (unif_zero.mpr hl))
  have hxy := hz
  rw [unif_aff hn, aff_inj] at hxy
  obtain ⟨hxx,hyy⟩ := hxy
  have hax : (stdPair τ).weierstrassP z / w^2 = x := by
    rw [hxx, mul_div_cancel_left₀ _ (pow_ne_zero _ h.ne)]
  have hay : (stdPair τ).derivWeierstrassP z / w^3 = 2*y := by
    apply (div_eq_iff (pow_ne_zero _ h.ne)).mpr
    linear_combination 2*hyy
  refine C.unique_point (v := ![x,2*y,1]) (hp.trans (C.π_e ..).symm) ?_ ?_
  · exact C.aff_local_iff.mpr ⟨ha,hx,hy⟩
  · simpa only [hax,hay] using C.rep_scaled h hn

end Bertrand325
