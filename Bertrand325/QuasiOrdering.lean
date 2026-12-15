module

public import Bertrand325.WeierstrassMovingQuasi
public import Bertrand325.MovingEllipticFrame
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace Bertrand325

open Matrix PeriodPair UpperHalfPlane OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped Matrix

/-- Rearranging the two marked periods leaves the underlying lattice fixed. -/
theorem movingPeriod_sameLattice (τ : ℍ) (w : ℂ) (hw : w ≠ 0) :
    (scalePair (stdPair τ) w hw).lattice = (scaledPeriodPair w hw τ).lattice := by
  change Submodule.span ℤ {w * (τ : ℂ),w*1} = Submodule.span ℤ {w,w*(τ:ℂ)}
  rw [mul_one, Set.pair_comm]

/-- The moving comparison table in the positive order `(w τ,w)` is the
usual analytic comparison with its columns interchanged. -/
theorem movingQuasiTable_columns (τ : ℍ) (w : ℂ) (hw : w ≠ 0) :
    let L := scalePair (stdPair τ) w hw
    let Q := quasiTable L (movingQuasiPeriods τ w)
    (movingEllipticComparisonGL w hw τ).val = !![Q 0 1,Q 0 0;Q 1 1,Q 1 0] := by
  let L := scalePair (stdPair τ) w hw
  let P := scaledPeriodPair w hw τ
  have e := movingPeriod_sameLattice τ w hw
  have hp : PrimitiveWP L (weierstrassZeta P) := by
    intro z hz
    have hwp : L.weierstrassP z = P.weierstrassP z := by rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,e]
    rw [hwp]
    exact weierstrassZeta_hasDerivAt P (e ▸ hz)
  let z := L.ω₁/2
  have hz : z ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hz' : z ∉ P.lattice := e ▸ hz
  have hq := movingQuasiPeriods_spec τ hw (weierstrassZeta P) hp z hz
  have h1 : L.ω₁ = P.ω₂ := rfl
  have h2 : L.ω₂ = P.ω₁ := mul_one w
  rw [h1] at hq
  have g1 := weierstrassZeta_add_lattice P ⟨P.ω₂,P.ω₂_mem_lattice⟩ hz'
  have g2 := weierstrassZeta_add_lattice P ⟨P.ω₁,P.ω₁_mem_lattice⟩ hz'
  have q₁ : weierstrassQuasiPeriod P ⟨P.ω₂,P.ω₂_mem_lattice⟩ = movingQuasiPeriods τ w 0 := by
    rw [← g1]
    change weierstrassZeta P (z + P.ω₂) - weierstrassZeta P z = _
    rw [hq.1, add_sub_cancel_left]
  have q₂ : weierstrassQuasiPeriod P ⟨P.ω₁,P.ω₁_mem_lattice⟩ = movingQuasiPeriods τ w 1 := by
    have hq' := hq.2
    rw [h2] at hq'
    rw [← g2]
    change weierstrassZeta P (z + P.ω₁) - weierstrassZeta P z = _
    rw [hq', add_sub_cancel_left]
  dsimp only
  rw [movingEllipticComparisonGL_entries]
  ext a b
  fin_cases a <;> fin_cases b
  · exact h2.symm
  · exact h1.symm
  · exact q₂
  · exact q₁

end Bertrand325
