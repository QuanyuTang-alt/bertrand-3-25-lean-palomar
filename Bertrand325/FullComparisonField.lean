module

public import Bertrand325.EllipticPeriodGraph
public import Bertrand325.EllipticKummerComparisonMHS
public import Bertrand325.MovingEllipticFrame
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Matrix OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open scoped UpperHalfPlane

/-- Inverse coordinates of an invertible matrix remain in the field of its
entries. This applies to the affine chart that keeps both a frame and its inverse. -/
theorem inverseMatrix_entries_mem {n : Type} [Fintype n] [DecidableEq n]
    (K : Subfield ℂ) (g : GL n ℂ) (h : ∀ i j, g.val i j ∈ K) :
    ∀ i j, (g⁻¹ : GL n ℂ).val i j ∈ K := by
  let A : Matrix n n K := fun i j => ⟨g.val i j, h i j⟩
  have hA : A.map K.subtype = g.val := rfl
  have hdet : A.det ≠ 0 := by
    intro hz
    have he : K.subtype A.det = g.val.det := by
      rw [RingHom.map_det]
      change (A.map K.subtype).det = g.val.det
      rw [hA]
    rw [hz, map_zero] at he
    exact g.det_ne_zero he.symm
  let B := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet
  have hB : Matrix.GeneralLinearGroup.map K.subtype B = g := Units.ext hA
  intro i j
  have hinv := congrArg Inv.inv hB
  rw [← map_inv] at hinv
  rw [← hinv]
  exact ((B⁻¹ : GL n K).val i j).2

theorem mulMatrix_entries_mem {n : Type} [Fintype n] [DecidableEq n]
    (K : Subfield ℂ) (g h : GL n ℂ)
    (hg : ∀ i j, g.val i j ∈ K) (hh : ∀ i j, h.val i j ∈ K) :
    ∀ i j, (g * h).val i j ∈ K := by
  intro i j
  change (∑ k, g.val i k * h.val k j) ∈ K
  exact K.sum_mem (fun k _ => K.mul_mem (hg i k) (hh k j))

theorem ellipticHomologyMatrix_entries_mem (K : Subfield ℂ) (g : GL (Fin 2) ℂ)
    (ht : theta ∈ K) (hg : ∀ i j, g.val i j ∈ K) :
    ∀ i j, theta * (glDual g).val i j ∈ K := by
  have hinv := inverseMatrix_entries_mem K g hg
  intro i j
  change theta * (g⁻¹).val j i ∈ K
  exact K.mul_mem ht (hinv j i)

theorem kummerBlock_entries_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Subfield ℂ) (L : ι → ℂ) (ht : theta ∈ K) (hL : ∀ i, L i ∈ K) :
    ∀ i j, (kummerComputedComparison L).val i j ∈ K := by
  rw [kummerComputedComparison, kummerAffine_matrix]
  rintro (i | i) (j | j)
  · exact ht
  · exact hL _
  · exact K.zero_mem
  · change (if i = j then (1 : ℂ) else 0) ∈ K
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem

private theorem ellipticBlock_entries_mem (K : Subfield ℂ) (τ : ℍ)
    (h : ∀ c, ellipticPeriodCoordinates (nomePeriodPair τ) c ∈ K) :
    ∀ i j, (ellipticComparisonGL τ).val i j ∈ K := by
  intro i j
  rw [ellipticComparisonGL_entries]
  fin_cases i <;> fin_cases j
  · exact K.one_mem
  · exact h .period₂
  · exact h .quasiPeriod₁
  · exact h .quasiPeriod₂

private theorem ellipticKummerBlocks_entries_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Subfield ℂ) (L : ι → ℂ) (ht : theta ∈ K) (hL : ∀ i, L i ∈ K) :
    ∀ {n : ℕ} (τ : Fin n → ℍ),
      (∀ i c, ellipticPeriodCoordinates (nomePeriodPair (τ i)) c ∈ K) →
      ∀ u v, (ellipticKummerComputedSys τ L).P.val u v ∈ K
  | 0, _, _ => kummerBlock_entries_mem K L ht hL
  | n + 1, τ, h => by
      have h₁ := ellipticBlock_entries_mem K (τ 0) (h 0)
      have h₂ := ellipticKummerBlocks_entries_mem K L ht hL (τ ∘ Fin.succ)
        (fun i => h i.succ)
      rintro (i | i) (j | j)
      · exact h₁ i j
      · exact K.zero_mem
      · exact K.zero_mem
      · exact h₂ i j

/-- The full block-diagonal comparison and its inverse have entries in the
reduced coordinate field of the actual normalized period graph. -/
theorem fullNormalizedComparison_entries_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (K : Subfield ℂ) (τ : Fin n → ℍ) (L : ι → ℂ)
    (h : ∀ c, ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i)) c ∈ K) :
    let C := (ellipticKummerTateComputedSys τ L).P
    (∀ i j, C.val i j ∈ K) ∧ (∀ i j, (C⁻¹).val i j ∈ K) := by
  let C := (ellipticKummerTateComputedSys τ L).P
  have ht : theta ∈ K := h (.inl none)
  have hL (i : ι) : L i ∈ K := h (.inl (some i))
  have h₁ := ellipticKummerBlocks_entries_mem K L ht hL τ (fun i c => h (.inr (i, c)))
  have h₂ := kummerBlock_entries_mem K (fun i : Empty => i.elim) ht (fun i => i.elim)
  have hC : ∀ i j, C.val i j ∈ K := by
    rintro (i | i) (j | j)
    · exact h₁ i j
    · exact K.zero_mem
    · exact K.zero_mem
    · exact h₂ i j
  exact ⟨hC, inverseMatrix_entries_mem K C hC⟩

end Bertrand325
