module

public import Bertrand325.WeierstrassLevelFourChange
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry UpperHalfPlane MatrixGroups Matrix
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Two oriented lattice frames that give the same two labelled torsion
points in any fixed level-four basis differ by an element of Γ(4). -/
theorem cubicPattern_levelFour_change_of_basis {S : Scheme.{0}} (C : Cubic S) (b : S.pt ℂ)
    {τ σ : ℍ} {w v : ℂ} (hτ : C.Pattern b τ w) (hσ : C.Pattern b σ v)
    (L : Matrix (Fin 2) (Fin 2) ℤ)
    (hL : IsUnit (L.map (Int.castRingHom (ZMod 4))))
    (hl : ∀ i, C.e b (w * ((L i 0 : ℂ) * (τ : ℂ) + (L i 1 : ℂ)) / 4) =
      C.e b (v * ((L i 0 : ℂ) * (σ : ℂ) + (L i 1 : ℂ)) / 4)) :
    ∃ g : SL(2, ℤ), g • τ = σ ∧ denom g τ = w⁻¹ * v ∧
      g.val.map (Int.cast : ℤ → ZMod 4) = 1 := by
  obtain ⟨g, hg, hden⟩ := (hσ.trans hτ.inv).modular
  have hwv : w * denom g τ = v := by
    rw [hden, ← mul_assoc, mul_inv_cancel₀ hτ.ne, one_mul]
  have hg₀ : w * ((g 0 0 : ℂ) * (τ : ℂ) + (g 0 1 : ℂ)) = v * (σ : ℂ) := by
    rw [← denom_mul, hg, ← mul_assoc, hwv]
  have hg₁ : w * ((g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)) = v := by
    rw [← denom_SL, hwv]
  let d (i j : Fin 2) : ℤ := L i j - (L i 0 * g 0 j + L i 1 * g 1 j)
  have hsub (i : Fin 2) :
      (((d i 0 : ℤ) : ℂ) * (τ : ℂ) + ((d i 1 : ℤ) : ℂ)) / 4 ∈ lat τ := by
    apply (hτ.mem _).mp
    convert C.e_eq.mp (hl i) using 1
    dsimp only [d]
    push_cast
    linear_combination -((L i 0 : ℂ) / 4) * hg₀ - ((L i 1 : ℂ) / 4) * hg₁
  have hd (i j : Fin 2) : (d i j : ZMod 4) = 0 := by
    obtain ⟨h₀, h₁⟩ := (tors_mem τ (d i 0) (d i 1) 4 (by decide)).mp (hsub i)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (d i j) 4).mpr
    fin_cases j <;> assumption
  refine ⟨g,hg,hden,?_⟩
  let A := L.map (Int.castRingHom (ZMod 4))
  have h : A * g.val.map (Int.cast : ℤ → ZMod 4) = A := by
    ext i j
    have hzero := hd i j
    dsimp only [d] at hzero
    push_cast at hzero
    simp only [A,Matrix.mul_apply,Fin.sum_univ_two,Matrix.map_apply]
    exact (sub_eq_zero.mp hzero).symm
  obtain ⟨U,hU⟩ := hL
  change (U : Matrix (Fin 2) (Fin 2) (ZMod 4)) = A at hU
  rw [← hU] at h
  calc
    g.val.map (Int.cast : ℤ → ZMod 4) =
        (↑U⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod 4)) * (↑U * g.val.map (Int.cast : ℤ → ZMod 4)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = 1 := by rw [h, Units.inv_mul]

end Bertrand325
