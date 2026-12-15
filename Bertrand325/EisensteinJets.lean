module

public import Bertrand325.Jets
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open UpperHalfPlane ModularForm EisensteinSeries Derivative
open scoped UpperHalfPlane Manifold

local notation "∂" => normalizedDerivOfComplex
local notation "A" => (E₄ : ℍ → ℂ)
local notation "B" => (E₆ : ℍ → ℂ)
local notation "C₂" => E2

private theorem normalized_div_at (F G : ℍ → ℂ) (hF : MDiff F) (hG : MDiff G)
    (τ : ℍ) (hne : G τ ≠ 0) :
    ∂ (F / G) τ = (∂ F τ * G τ - F τ * ∂ G τ) / G τ ^ 2 := by
  have h₁ := (UpperHalfPlane.mdifferentiableAt_iff.mp (hF τ)).hasDerivAt
  have h₂ := (UpperHalfPlane.mdifferentiableAt_iff.mp (hG τ)).hasDerivAt
  have h := HasDerivAt.div h₁ h₂ (by simpa [Function.comp_apply, ofComplex_apply] using hne)
  unfold normalizedDerivOfComplex
  change theta⁻¹ * deriv ((F ∘ ofComplex) / (G ∘ ofComplex)) (τ : ℂ) = _
  rw [h.deriv]
  simp only [Function.comp_apply, ofComplex_apply]
  unfold theta
  ring

/-- The Eisenstein expression for 1728 times the modular discriminant. -/
def eisensteinDisc : ℍ → ℂ := A ^ 3 - B ^ 2

local notation "disc" => eisensteinDisc

private theorem disc_ne_zero (τ : ℍ) : disc τ ≠ 0 := by
  have h := ModularForm.discriminant_ne_zero τ
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] at h
  exact fun hz => h (by change disc τ / 1728 = 0; rw [hz, zero_div])

private theorem hA : MDiff A := E₄.holo'
private theorem hB : MDiff B := E₆.holo'

private theorem disc_mdiff : MDiff disc :=
  (hA.pow 3).sub (hB.pow 2)

private theorem dA (τ : ℍ) : ∂ A τ = (C₂ τ * A τ - B τ) / 3 := by
  have h := congrFun normalizedDerivOfComplex_E₄ τ
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply] at h
  rw [h]; ring

private theorem dB (τ : ℍ) : ∂ B τ = (C₂ τ * B τ - A τ ^ 2) / 2 := by
  have h := congrFun normalizedDerivOfComplex_E₆ τ
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at h
  rw [h]; ring

private theorem dDisc (τ : ℍ) : ∂ disc τ = C₂ τ * disc τ := by
  unfold eisensteinDisc
  rw [normalizedDerivOfComplex_sub (A ^ 3) (B ^ 2) (hA.pow 3) (hB.pow 2),
    normalizedDerivOfComplex_pow A 3 hA, normalizedDerivOfComplex_pow B 2 hB]
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply, dA, dB]
  ring

/-- First normalized derivative of the classical modular invariant, without dividing by E₄. -/
theorem normalized_j_eq_eisenstein (τ : ℍ) :
    ∂ j τ = -1728 * A τ ^ 2 * B τ / disc τ := by
  have h : j = ((1728 : ℂ) • A ^ 3) / disc := by
    funext z
    exact j_eq_eisenstein z
  rw [h, normalized_div_at _ _ ((hA.pow 3).const_smul _) disc_mdiff τ (disc_ne_zero τ),
    normalizedDerivOfComplex_smul _ _ (hA.pow 3), normalizedDerivOfComplex_pow _ 3 hA]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Pi.natCast_apply, dA, dDisc]
  field_simp [disc_ne_zero τ]
  ring

/-- Second normalized derivative, by differentiating the first formula and using Ramanujan. -/
theorem normalized_j_second_eq_eisenstein (τ : ℍ) :
    ∂ (∂ j) τ = (1728 * (A τ ^ 4 / 2 + 2 * A τ * B τ ^ 2 / 3 -
      C₂ τ * A τ ^ 2 * B τ / 6)) / disc τ := by
  have h : ∂ j = ((-1728 : ℂ) • (A ^ 2 * B)) / disc := by
    funext z
    rw [normalized_j_eq_eisenstein]
    simp only [Pi.div_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply]
    ring
  have hd : MDiff (A ^ 2 * B) := (hA.pow 2).mul hB
  rw [h, normalized_div_at _ _ (hd.const_smul _) disc_mdiff τ (disc_ne_zero τ),
    normalizedDerivOfComplex_smul _ _ hd,
    normalizedDerivOfComplex_mul _ _ (hA.pow 2) hB,
    normalizedDerivOfComplex_pow _ 2 hA]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul,
    Pi.natCast_apply, dA, dB, dDisc]
  field_simp [disc_ne_zero τ]
  ring

/-- The Eisenstein triple can be recovered over any complex subfield containing
`j`, `D j`, and `D² j`, provided the zeroth-order value is transcendental. -/
theorem eisenstein_mem_of_modular_jet (K : Subfield ℂ) (τ : ℍ)
    (ht : Transcendental ℚ (j τ)) (h : ∀ i, modularJet (nome τ) i ∈ K) :
    C₂ τ ∈ K ∧ A τ ∈ K ∧ B τ ∈ K := by
  let x := j τ
  let u := ∂ j τ
  let v := ∂ (∂ j) τ
  let a := A τ
  let b := B τ
  let c := C₂ τ
  let δ := disc τ
  have hδ : δ ≠ 0 := disc_ne_zero τ
  have hδeq : δ = a ^ 3 - b ^ 2 := rfl
  have hx : x ≠ 0 := ht.ne_zero
  have hx1728 : x ≠ 1728 := by
    intro he
    apply ht
    change IsAlgebraic ℚ x
    rw [he]
    exact isAlgebraic_natCast 1728
  have hxK : x ∈ K := by
    change j τ ∈ K
    rw [← J_nome]
    exact h 0
  have huK : u ∈ K := by
    change ∂ j τ ∈ K
    rw [normalizedDeriv_j]
    exact h 1
  have hvK : v ∈ K := by
    change ∂ (∂ j) τ ∈ K
    rw [normalizedDeriv_j_second]
    exact h 2
  have hxF : x = 1728 * a ^ 3 / δ := j_eq_eisenstein τ
  have huF : u = -1728 * a ^ 2 * b / δ := normalized_j_eq_eisenstein τ
  have hvF : v = 1728 * (a ^ 4 / 2 + 2 * a * b ^ 2 / 3 - c * a ^ 2 * b / 6) / δ :=
    normalized_j_second_eq_eisenstein τ
  have ha : a ≠ 0 := by
    intro he
    exact hx (by rw [hxF, he]; norm_num)
  have hb : b ≠ 0 := by
    intro he
    apply hx1728
    have hd : δ = a ^ 3 := by rw [hδeq, he]; ring
    rw [hxF, hd]
    field_simp
  have hu : u ≠ 0 := by
    rw [huF]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hb) hδ
  let R := -u / x
  have hRK : R ∈ K := K.div_mem (K.neg_mem huK) hxK
  have hR : R = b / a := by
    dsimp [R]
    rw [hxF, huF]
    field_simp
  have hd : 1 - (1728 : ℂ) / x ≠ 0 := by
    intro he
    have hh : 1728 / x = 1 := by linear_combination -he
    exact hx1728 (by simpa using ((div_eq_iff hx).mp hh).symm)
  have haF : a = R ^ 2 / (1 - 1728 / x) := by
    apply (eq_div_iff hd).mpr
    rw [hR, hxF]
    field_simp
    rw [hδeq]
    ring
  have haK : a ∈ K := haF ▸ K.div_mem (K.pow_mem hRK 2)
    (K.sub_mem K.one_mem (K.div_mem (natCast_mem K 1728) hxK))
  have hbF : b = R * a := by rw [hR, div_mul_cancel₀ _ ha]
  have hbK : b ∈ K := hbF ▸ K.mul_mem hRK haK
  have hδK : δ ∈ K := hδeq ▸ K.sub_mem (K.pow_mem haK 3) (K.pow_mem hbK 2)
  let W := 1728 * (a ^ 4 / 2 + 2 * a * b ^ 2 / 3) / δ
  have hWK : W ∈ K := K.div_mem (K.mul_mem (natCast_mem K 1728)
    (K.add_mem (K.div_mem (K.pow_mem haK 4) (natCast_mem K 2))
    (K.div_mem (K.mul_mem (K.mul_mem (natCast_mem K 2) haK) (K.pow_mem hbK 2)) (natCast_mem K 3)))) hδK
  have hcF : c = 6 * (v - W) / u := by
    apply (eq_div_iff hu).mpr
    rw [hvF, huF]
    dsimp only [W]
    ring
  change c ∈ K ∧ a ∈ K ∧ b ∈ K
  refine ⟨?_, haK, hbK⟩
  rw [hcF]
  exact K.div_mem (K.mul_mem (natCast_mem K 6) (K.sub_mem hvK hWK)) huK

/-- The modular jet is recovered from the Eisenstein triple without any
transcendence assumption. -/
theorem modular_jet_mem_of_eisenstein (K : Subfield ℂ) (τ : ℍ)
    (hc : C₂ τ ∈ K) (ha : A τ ∈ K) (hb : B τ ∈ K) :
    ∀ i, modularJet (nome τ) i ∈ K := by
  have hd : disc τ ∈ K := K.sub_mem (K.pow_mem ha 3) (K.pow_mem hb 2)
  have hs : (1728 : ℂ) ∈ K := natCast_mem K 1728
  have hm2 : (2 : ℂ) ∈ K := natCast_mem K 2
  have hm3 : (3 : ℂ) ∈ K := natCast_mem K 3
  have hm6 : (6 : ℂ) ∈ K := natCast_mem K 6
  intro i
  fin_cases i
  · change J (nome τ) ∈ K
    rw [J_nome, j_eq_eisenstein]
    exact K.div_mem (K.mul_mem hs (K.pow_mem ha 3)) hd
  · change modularJet (nome τ) 1 ∈ K
    rw [← normalizedDeriv_j, normalized_j_eq_eisenstein]
    exact K.div_mem (K.mul_mem (K.mul_mem (K.neg_mem hs) (K.pow_mem ha 2)) hb) hd
  · change modularJet (nome τ) 2 ∈ K
    rw [← normalizedDeriv_j_second, normalized_j_second_eq_eisenstein]
    exact K.div_mem (K.mul_mem hs (K.sub_mem (K.add_mem
      (K.div_mem (K.pow_mem ha 4) hm2)
      (K.div_mem (K.mul_mem (K.mul_mem hm2 ha) (K.pow_mem hb 2)) hm3))
      (K.div_mem (K.mul_mem (K.mul_mem hc (K.pow_mem ha 2)) hb) hm6))) hd

/-- At a transcendental `j`-value the two triples generate the same field,
expressed here by their equivalent containment in every complex subfield. -/
theorem modular_jet_mem_iff_eisenstein (K : Subfield ℂ) (τ : ℍ) (ht : Transcendental ℚ (j τ)) :
    (∀ i, modularJet (nome τ) i ∈ K) ↔ C₂ τ ∈ K ∧ A τ ∈ K ∧ B τ ∈ K :=
  ⟨eisenstein_mem_of_modular_jet K τ ht, fun h => modular_jet_mem_of_eisenstein K τ h.1 h.2.1 h.2.2⟩

end Bertrand325
