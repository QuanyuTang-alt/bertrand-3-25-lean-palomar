module

public import Bertrand325.WeierstrassShortLevel
public import Bertrand325.EllipticFourTorsionBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry UpperHalfPlane Matrix
open WeierstrassCurve
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Modularity.EC

/-- The two explicit root halves give a basis, expressed in the positive
lattice coordinates of the actual short Weierstrass uniformization. -/
theorem shortUniformization_splitLevelFour (τ : ℍ)
    {u v w r₀₁ r₀₂ r₁₀ r₁₂ : ℂ}
    (hsum : u + v + w = 0)
    (hA : (Short τ).a₄ = u*v+u*w+v*w) (hB : (Short τ).a₆ = -(u*v*w))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hr₀₁ : r₀₁ ^ 2 = u-v) (hr₀₂ : r₀₂ ^ 2 = u-w)
    (hr₁₀ : r₁₀ ^ 2 = v-u) (hr₁₂ : r₁₂ ^ 2 = v-w) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℤ, IsUnit (L.map (Int.castRingHom (ZMod 4))) ∧
      ∀ j : Fin 2,
        let x := (![u+r₀₁*r₀₂, v+r₁₀*r₁₂] : Fin 2 → ℂ) j
        let y := (![r₀₁*r₀₂*(r₀₁+r₀₂), r₁₀*r₁₂*(r₁₀+r₁₂)] : Fin 2 → ℂ) j
        ∃ h : (Short τ).toAffine.Equation x y,
          unif τ (((τ : ℂ) * L j 0 + L j 1) / 4) = (Short τ).aff x y h := by
  classical
  let D := Short τ
  let W := D.toAffine
  have h₁ : W.a₁ = 0 := rfl
  have h₂ : W.a₂ = 0 := rfl
  have h₃ : W.a₃ = 0 := rfl
  have hsum' : v + u + w = 0 := by simpa only [add_comm v u] using hsum
  have hsum'' : w + u + v = 0 := by linear_combination hsum
  have hA' : W.a₄ = v*u+v*w+u*w := by rw [hA]; ring
  have hA'' : W.a₄ = w*u+w*v+u*v := by rw [hA]; ring
  have hB' : W.a₆ = -(v*u*w) := by rw [hB]; ring
  have hB'' : W.a₆ = -(w*u*v) := by rw [hB]; ring
  have eP := split_short_half_nonsingular h₁ h₂ h₃ hsum hA hB huv huw hvw hr₀₁ hr₀₂
  have eQ := split_short_half_nonsingular h₁ h₂ h₃ hsum' hA' hB' huv.symm hvw huw hr₁₀ hr₁₂
  let P := D.aff _ _ ((Affine.nonsingular_iff' _ _).mp eP).1
  let Q := D.aff _ _ ((Affine.nonsingular_iff' _ _).mp eQ).1
  have hu := split_short_root_nonsingular h₁ h₂ h₃ hsum hA hB huv huw
  have hv := split_short_root_nonsingular h₁ h₂ h₃ hsum' hA' hB' huv.symm hvw
  have hw := split_short_root_nonsingular h₁ h₂ h₃ hsum'' hA'' hB'' huw.symm hvw.symm
  have hP : (2 : ℕ) • D.affineEquiv P = Affine.Point.some u 0 hu := by
    rw [show D.affineEquiv P = Affine.Point.some _ _ eP by simp [P,affineEquiv_aff]]
    exact split_short_half_double h₁ h₂ h₃ hsum hA hB huv huw hvw hr₀₁ hr₀₂
  have hQ : (2 : ℕ) • D.affineEquiv Q = Affine.Point.some v 0 hv := by
    rw [show D.affineEquiv Q = Affine.Point.some _ _ eQ by simp [Q,affineEquiv_aff]]
    exact split_short_half_double h₁ h₂ h₃ hsum' hA' hB' huv.symm hvw huw hr₁₀ hr₁₂
  have rel (m n : ℤ) : m • P + n • Q = 0 ↔ (4 : ℤ) ∣ m ∧ (4 : ℤ) ∣ n := by
    rw [← D.affineEquiv.injective.eq_iff, map_add, map_zsmul, map_zsmul, map_zero]
    exact split_short_halves_relation_iff h₁ h₂ h₃ hsum huv hu hv hw _ _ hP hQ m n
  have h4P : (4 : ℕ) • P = 0 := by
    have hp := (rel 4 0).mpr ⟨dvd_refl _, dvd_zero _⟩
    change ((4 : ℕ) : ℤ) • P + (0 : ℤ) • Q = 0 at hp
    simpa only [natCast_zsmul, zero_zsmul, add_zero] using hp
  have h4Q : (4 : ℕ) • Q = 0 := by
    have hq := (rel 0 4).mpr ⟨dvd_zero _, dvd_refl _⟩
    change (0 : ℤ) • P + ((4 : ℕ) : ℤ) • Q = 0 at hq
    simpa only [natCast_zsmul, zero_zsmul, zero_add] using hq
  obtain ⟨a,ha⟩ := shortLevelInPeriodOrder_surj τ P h4P
  obtain ⟨b,hb⟩ := shortLevelInPeriodOrder_surj τ Q h4Q
  choose a' ea using fun j => ZMod.intCast_surjective (a j)
  choose b' eb using fun j => ZMod.intCast_surjective (b j)
  let L : Matrix (Fin 2) (Fin 2) ℤ := ![a',b']
  have L₀ : (fun j => (L 0 j : ZMod 4)) = a := funext ea
  have L₁ : (fun j => (L 1 j : ZMod 4)) = b := funext eb
  refine ⟨L, levelFourRows_isUnit (shortLevelInPeriodOrder τ) L ?_, ?_⟩
  · intro m n h
    change m • shortLevelInPeriodOrder τ (fun j => (L 0 j : ZMod 4)) +
      n • shortLevelInPeriodOrder τ (fun j => (L 1 j : ZMod 4)) = 0 at h
    rw [L₀,L₁,ha,hb] at h
    exact (rel m n).mp h
  intro j
  have h₀ := shortLevelInPeriodOrder_intCast τ (L 0)
  have h₁' := shortLevelInPeriodOrder_intCast τ (L 1)
  rw [L₀,ha] at h₀
  rw [L₁,hb] at h₁'
  fin_cases j
  · exact ⟨_, h₀.symm⟩
  · exact ⟨_, h₁'.symm⟩

end Bertrand325
