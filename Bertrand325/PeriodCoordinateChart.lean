module

public import Bertrand325.EisensteinJets
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open UpperHalfPlane ModularForm EisensteinSeries Derivative
open scoped UpperHalfPlane Manifold Topology

def weightFourScale : ℂ := (4 / 3 : ℂ) * (Real.pi : ℂ) ^ 4
def weightSixScale : ℂ := (8 / 27 : ℂ) * (Real.pi : ℂ) ^ 6

/-- The two Weierstrass coefficients in scale and upper-half-plane coordinates. -/
def periodLatticeCoordinateMap (p : ℂ × ℂ) : ℂ × ℂ :=
  (weightFourScale * ((p.1 ^ 4)⁻¹ * E₄ (ofComplex p.2)),
    weightSixScale * ((p.1 ^ 6)⁻¹ * E₆ (ofComplex p.2)))

private def periodChartRow (a b : ℂ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ

private theorem periodChartRow_apply (a b : ℂ) (v : ℂ × ℂ) :
    periodChartRow a b v = a * v.1 + b * v.2 := rfl

private theorem hasStrictDerivAt_modular (F : ℍ → ℂ) (hF : MDiff F) (τ : ℍ) :
    HasStrictDerivAt (F ∘ ofComplex) (deriv (F ∘ ofComplex) (τ : ℂ)) (τ : ℂ) := by
  have hd : DifferentiableOn ℂ (F ∘ ofComplex) {z | 0 < z.im} := by
    intro z hz
    exact ((UpperHalfPlane.mdifferentiableAt_iff).mp (hF ⟨z, hz⟩)).differentiableWithinAt
  have hn : {z : ℂ | 0 < z.im} ∈ 𝓝 (τ : ℂ) :=
    isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  exact (hd.analyticAt hn).hasStrictDerivAt

private theorem periodChart_E4_deriv (τ : ℍ) :
    deriv ((E₄ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) = theta * ((E2 τ * E₄ τ - E₆ τ) / 3) := by
  have h := congrFun normalizedDerivOfComplex_E₄ τ
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply] at h
  change theta⁻¹ * deriv ((E₄ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) = _ at h
  calc
    _ = theta * (theta⁻¹ * deriv ((E₄ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ theta_ne_zero, one_mul]
    _ = _ := by rw [h]; ring

private theorem periodChart_E6_deriv (τ : ℍ) :
    deriv ((E₆ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) = theta * ((E2 τ * E₆ τ - E₄ τ ^ 2) / 2) := by
  have h := congrFun normalizedDerivOfComplex_E₆ τ
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at h
  change theta⁻¹ * deriv ((E₆ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) = _ at h
  calc
    _ = theta * (theta⁻¹ * deriv ((E₆ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ theta_ne_zero, one_mul]
    _ = _ := by rw [h]; ring

private theorem hasStrictFDerivAt_scaledModular (n : ℕ) (F : ℍ → ℂ) (hF : MDiff F)
    (τ : ℍ) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => (p.1 ^ n)⁻¹ * F (ofComplex p.2))
      (periodChartRow (-(n : ℂ) * F τ) (deriv (F ∘ ofComplex) (τ : ℂ))) (1, (τ : ℂ)) := by
  let p : ℂ × ℂ := (1, (τ : ℂ))
  have hs : HasStrictDerivAt (fun s : ℂ => (s ^ n)⁻¹) (-(n : ℂ)) 1 := by
    have hpow : HasStrictDerivAt (fun s : ℂ => s ^ n) (n : ℂ) 1 := by
      simpa only [one_pow, mul_one] using hasStrictDerivAt_pow n (1 : ℂ)
    have hinv : HasStrictDerivAt (fun s : ℂ => s⁻¹) (-1) ((1 : ℂ) ^ n) := by
      simpa only [one_pow, inv_one] using hasStrictDerivAt_inv (x := (1 : ℂ)) one_ne_zero
    have hh := hinv.comp 1 hpow
    rw [neg_one_mul] at hh
    exact hh
  let fst := ContinuousLinearMap.fst ℂ ℂ ℂ
  let snd := ContinuousLinearMap.snd ℂ ℂ ℂ
  let q := deriv (F ∘ ofComplex) (τ : ℂ)
  let A := (ContinuousLinearMap.toSpanSingleton ℂ (-(n : ℂ))).comp fst
  let B := (ContinuousLinearMap.toSpanSingleton ℂ q).comp snd
  have hf : HasStrictFDerivAt (Prod.fst : ℂ × ℂ → ℂ) fst p := hasStrictFDerivAt_fst
  have hg : HasStrictFDerivAt (Prod.snd : ℂ × ℂ → ℂ) snd p := hasStrictFDerivAt_snd
  have h₁ : HasStrictFDerivAt (fun x : ℂ × ℂ => (x.1 ^ n)⁻¹) A p := by
    exact HasStrictFDerivAt.comp (f := (Prod.fst : ℂ × ℂ → ℂ))
      (g := fun s : ℂ => (s ^ n)⁻¹) p hs.hasStrictFDerivAt hf
  have h₂ : HasStrictFDerivAt (fun x : ℂ × ℂ => F (ofComplex x.2)) B p := by
    exact (hasStrictDerivAt_modular F hF τ).hasStrictFDerivAt.comp p hg
  have hAB : (p.1 ^ n)⁻¹ • B + F (ofComplex p.2) • A =
      periodChartRow (-(n : ℂ) * F τ) q := by
    apply ContinuousLinearMap.ext
    intro v
    simp [A, B, fst, snd, p, q, periodChartRow_apply, smul_eq_mul]
    ring
  change HasStrictFDerivAt (fun x : ℂ × ℂ => (x.1 ^ n)⁻¹ * F (ofComplex x.2)) _ p
  rw [← hAB]
  exact h₁.mul h₂

private theorem hasStrictFDerivAt_weighted (n : ℕ) (F : ℍ → ℂ) (hF : MDiff F)
    (τ : ℍ) (c : ℂ) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => c * ((p.1 ^ n)⁻¹ * F (ofComplex p.2)))
      (periodChartRow (c * (-(n : ℂ) * F τ)) (c * deriv (F ∘ ofComplex) (τ : ℂ))) (1, (τ : ℂ)) := by
  have h : c • periodChartRow (-(n : ℂ) * F τ) (deriv (F ∘ ofComplex) (τ : ℂ)) =
      periodChartRow (c * (-(n : ℂ) * F τ)) (c * deriv (F ∘ ofComplex) (τ : ℂ)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [periodChartRow_apply, smul_eq_mul]
    ring
  rw [← h]
  exact (hasStrictFDerivAt_scaledModular n F hF τ).const_mul c

private def periodChartLinearEquiv (a b c d : ℂ) (h : a * d - b * c ≠ 0) :
    (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := by
  let m := (periodChartRow a b).prod (periodChartRow c d)
  let det := a * d - b * c
  let inv := (periodChartRow (d / det) (-b / det)).prod (periodChartRow (-c / det) (a / det))
  have hm (v : ℂ × ℂ) : m v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := rfl
  have hi (v : ℂ × ℂ) : inv v =
      ((d / det) * v.1 + (-b / det) * v.2, (-c / det) * v.1 + (a / det) * v.2) := rfl
  have hdet : det ≠ 0 := h
  have hmul (v : ℂ) : (a * d - b * c) * (det⁻¹ * v) = v := by
    change det * (det⁻¹ * v) = v
    rw [← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
  refine ⟨⟨m.toLinearMap, inv, ?_, ?_⟩, m.continuous, inv.continuous⟩
  · intro x
    change inv (m x) = x
    rw [hi, hm]
    apply Prod.ext
    · exact (show (d / det) * (a * x.1 + b * x.2) + (-b / det) * (c * x.1 + d * x.2) =
          (a * d - b * c) * (det⁻¹ * x.1) by ring).trans (hmul _)
    · exact (show (-c / det) * (a * x.1 + b * x.2) + (a / det) * (c * x.1 + d * x.2) =
          (a * d - b * c) * (det⁻¹ * x.2) by ring).trans (hmul _)
  · intro x
    change m (inv x) = x
    rw [hm, hi]
    apply Prod.ext
    · exact (show a * ((d / det) * x.1 + (-b / det) * x.2) +
          b * ((-c / det) * x.1 + (a / det) * x.2) =
          (a * d - b * c) * (det⁻¹ * x.1) by ring).trans (hmul _)
    · exact (show c * ((d / det) * x.1 + (-b / det) * x.2) +
          d * ((-c / det) * x.1 + (a / det) * x.2) =
          (a * d - b * c) * (det⁻¹ * x.2) by ring).trans (hmul _)

/-- At a normalized marked lattice, the coefficient map has an invertible
derivative by the Ramanujan identities and nonvanishing discriminant. -/
theorem periodLatticeCoordinateMap_hasInvertibleDerivative (τ : ℍ) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      HasStrictFDerivAt periodLatticeCoordinateMap (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
        (1, (τ : ℂ)) := by
  let a := weightFourScale * (-(4 : ℂ) * E₄ τ)
  let b := weightFourScale * deriv ((E₄ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ)
  let c := weightSixScale * (-(6 : ℂ) * E₆ τ)
  let d := weightSixScale * deriv ((E₆ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ)
  have hdet : a * d - b * c ≠ 0 := by
    have hval : a * d - b * c =
        (weightFourScale * weightSixScale * theta * 2) * (E₄ τ ^ 3 - E₆ τ ^ 2) := by
      dsimp only [a, b, c, d]
      rw [periodChart_E4_deriv, periodChart_E6_deriv]
      ring
    rw [hval]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hg₂ : weightFourScale ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hπ)
    have hg₃ : weightSixScale ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hπ)
    have hΔ : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := by
      intro hz
      apply discriminant_ne_zero τ
      rw [discriminant_eq_E₄_cube_sub_E₆_sq, hz, zero_div]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hg₂ hg₃) theta_ne_zero) (by norm_num)) hΔ
  refine ⟨periodChartLinearEquiv a b c d hdet, ?_⟩
  change HasStrictFDerivAt periodLatticeCoordinateMap
    ((periodChartRow a b).prod (periodChartRow c d)) (1, (τ : ℂ))
  exact (hasStrictFDerivAt_weighted 4 E₄ E₄.holo' τ weightFourScale).prodMk
    (hasStrictFDerivAt_weighted 6 E₆ E₆.holo' τ weightSixScale)

/-- There is an open chart around the normalized marked lattice with
Weierstrass coefficients as its local coordinates. -/
theorem exists_periodLatticeCoordinateChart (τ : ℍ) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      (e : (ℂ × ℂ) → (ℂ × ℂ)) = periodLatticeCoordinateMap ∧ (1, (τ : ℂ)) ∈ e.source := by
  obtain ⟨L, hL⟩ := periodLatticeCoordinateMap_hasInvertibleDerivative τ
  exact ⟨hL.toOpenPartialHomeomorph periodLatticeCoordinateMap,
    hL.toOpenPartialHomeomorph_coe, hL.mem_toOpenPartialHomeomorph_source⟩

end Bertrand325
