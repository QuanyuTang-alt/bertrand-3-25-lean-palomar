module

public import Bertrand325.MarkedPeriodSection
public import Bertrand325.MovingEllipticFrame
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open UpperHalfPlane ModularForm EisensteinSeries
open scoped UpperHalfPlane Manifold Topology

theorem analyticAt_ofComplex_modular (F : ℍ → ℂ) (hF : MDiff F) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (F ∘ ofComplex) z := by
  apply DifferentiableOn.analyticAt _ (isOpen_upperHalfPlaneSet.mem_nhds hz)
  intro w hw
  exact ((UpperHalfPlane.mdifferentiableAt_iff).mp (hF ⟨w, hw⟩)).differentiableWithinAt

theorem periodLatticeCoordinateMap_analyticAt (p : markedPeriodDomain) :
    AnalyticAt ℂ periodLatticeCoordinateMap p.1 := by
  have h (n : ℕ) (F : ℍ → ℂ) (hF : MDiff F) (c : ℂ) :
      AnalyticAt ℂ (fun x : ℂ × ℂ => c * ((x.1 ^ n)⁻¹ * F (ofComplex x.2))) p.1 :=
    analyticAt_const.mul
      (((analyticAt_fst.pow n).inv (pow_ne_zero n p.2.1)).mul
        ((analyticAt_ofComplex_modular F hF p.2.2).comp analyticAt_snd))
  exact (h 4 E₄ E₄.holo' _).prod (h 6 E₆ E₆.holo' _)

/-- The Jacobian is invertible at every admissible scale. Its normalized
form is related by invertible diagonal maps. -/
theorem periodLatticeCoordinateMap_hasInvertibleDerivative_at (p : markedPeriodDomain) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      HasStrictFDerivAt periodLatticeCoordinateMap L.toContinuousLinearMap p.1 := by
  let s := p.1.1
  let τ := ofComplex p.1.2
  have hs : s ≠ 0 := p.2.1
  have hτ : (τ : ℂ) = p.1.2 :=
    congrArg ((↑) : ℍ → ℂ) (ofComplex_apply_of_im_pos p.2.2)
  let scale (u : ℂ) (hu : u ≠ 0) := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 u hu)
  let A := (scale s⁻¹ (inv_ne_zero hs)).prodCongr (.refl ℂ ℂ)
  let B := (scale (s ^ 4)⁻¹ (inv_ne_zero (pow_ne_zero 4 hs))).prodCongr
    (scale (s ^ 6)⁻¹ (inv_ne_zero (pow_ne_zero 6 hs)))
  have hA : A p.1 = (1, (τ : ℂ)) := by
    change (s * s⁻¹, p.1.2) = _
    rw [mul_inv_cancel₀ hs, hτ]
  have hv (n : ℕ) (w c : ℂ) : c * (((w * s⁻¹) ^ n)⁻¹) * (s ^ n)⁻¹ =
      c * (w ^ n)⁻¹ := by
    rw [mul_pow, mul_inv_rev, inv_pow, inv_inv]
    calc
      _ = c * (w ^ n)⁻¹ * (s ^ n * (s ^ n)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]
  have hmap : B ∘ periodLatticeCoordinateMap ∘ A = periodLatticeCoordinateMap := by
    funext w
    change (weightFourScale * (((w.1 * s⁻¹) ^ 4)⁻¹ * E₄ (ofComplex w.2)) * (s ^ 4)⁻¹,
      weightSixScale * (((w.1 * s⁻¹) ^ 6)⁻¹ * E₆ (ofComplex w.2)) * (s ^ 6)⁻¹) = _
    apply Prod.ext
    · change _ = weightFourScale * ((w.1 ^ 4)⁻¹ * E₄ (ofComplex w.2))
      linear_combination hv 4 w.1 (weightFourScale * E₄ (ofComplex w.2))
    · change _ = weightSixScale * ((w.1 ^ 6)⁻¹ * E₆ (ofComplex w.2))
      linear_combination hv 6 w.1 (weightSixScale * E₆ (ofComplex w.2))
  obtain ⟨L, hL⟩ := periodLatticeCoordinateMap_hasInvertibleDerivative τ
  have hL' : HasStrictFDerivAt periodLatticeCoordinateMap L.toContinuousLinearMap (A p.1) :=
    hA.symm ▸ hL
  refine ⟨(A.trans L).trans B, ?_⟩
  rw [← hmap]
  exact B.toContinuousLinearMap.hasStrictFDerivAt.comp p.1
    (hL'.comp p.1 A.toContinuousLinearMap.hasStrictFDerivAt)

/-- The inverse of the marked chart is holomorphic on the oriented scale
and ratio domain. -/
theorem periodLatticeCoordinateChart_analyticAt_symm
    (e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ))
    (he : (e : (ℂ × ℂ) → (ℂ × ℂ)) = periodLatticeCoordinateMap)
    {y : ℂ × ℂ} (hy : y ∈ e.target) (hd : e.symm y ∈ markedPeriodDomain) :
    AnalyticAt ℂ e.symm y := by
  let x : markedPeriodDomain := ⟨e.symm y, hd⟩
  obtain ⟨L, hL⟩ := periodLatticeCoordinateMap_hasInvertibleDerivative_at x
  refine e.analyticAt_symm (i := L) hy ?_ ?_
  · rw [he]
    exact periodLatticeCoordinateMap_analyticAt x
  · rw [he]
    exact hL.hasFDerivAt.fderiv

/-- Comparison entries extended as functions of the two marked complex
parameters. -/
def markedPeriodMatrix (p : ℂ × ℂ) : Fin 2 → Fin 2 → ℂ :=
  let a := (1 / 3 : ℂ) * (Real.pi : ℂ) ^ 2 * E2 (ofComplex p.2)
  !![p.1, p.1 * p.2; p.1⁻¹ * a, p.1⁻¹ * (p.2 * a - theta)]

theorem markedPeriodMatrix_eq (p : markedPeriodDomain) :
    markedPeriodMatrix p.1 =
      (movingEllipticComparisonGL p.1.1 p.2.1 (ofComplex p.1.2)).val := by
  let P := markedPeriodPair p
  have h₁ : P.ω₁ = p.1.1 := (markedPeriodPair_periods p).1
  have h₂ : P.ω₂ = p.1.1 * p.1.2 := (markedPeriodPair_periods p).2
  have hq₁ := markedPeriodPair_first_quasiPeriod p
  have hq₂ := markedPeriodPair_second_quasiPeriod p
  rw [movingEllipticComparisonGL_entries]
  change markedPeriodMatrix p.1 =
    !![P.ω₁, P.ω₂; weierstrassQuasiPeriod P ⟨P.ω₁, P.ω₁_mem_lattice⟩,
      weierstrassQuasiPeriod P ⟨P.ω₂, P.ω₂_mem_lattice⟩]
  ext i j
  fin_cases i <;> fin_cases j
  · exact h₁.symm
  · exact h₂.symm
  · exact hq₁.symm
  · exact hq₂.symm

theorem markedPeriodMatrix_analyticAt (p : markedPeriodDomain) :
    AnalyticAt ℂ markedPeriodMatrix p.1 := by
  let a (x : ℂ × ℂ) := (1 / 3 : ℂ) * (Real.pi : ℂ) ^ 2 * E2 (ofComplex x.2)
  have ha : AnalyticAt ℂ a p.1 :=
    analyticAt_const.mul
      ((analyticAt_ofComplex_modular E2 E2_mdifferentiable p.2.2).comp analyticAt_snd)
  have hs : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1⁻¹) p.1 := analyticAt_fst.inv p.2.1
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact analyticAt_fst
  · exact analyticAt_fst.mul analyticAt_snd
  · exact hs.mul ha
  · exact hs.mul ((analyticAt_snd.mul ha).sub analyticAt_const)

open Classical in
/-- A total matrix-valued extension of the period comparison on the
admissible lattice parameters. -/
def movingEllipticComparisonExtension (x : ℂ × ℂ) : GL (Fin 2) ℂ :=
  if hx : x ∈ markedPeriodDomain then movingEllipticComparisonGL x.1 hx.1 (ofComplex x.2)
  else 1

theorem movingEllipticComparisonExtension_analyticAt (p : markedPeriodDomain) :
    AnalyticAt ℂ (fun x i j => (movingEllipticComparisonExtension x).val i j) p.1 := by
  apply (markedPeriodMatrix_analyticAt p).congr
  filter_upwards [isOpen_markedPeriodDomain.mem_nhds p.2] with x hx
  simpa only [movingEllipticComparisonExtension, dif_pos hx] using markedPeriodMatrix_eq ⟨x, hx⟩

theorem markedPeriodMatrix_analyticAt_chart
    (e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ))
    (he : (e : (ℂ × ℂ) → (ℂ × ℂ)) = periodLatticeCoordinateMap)
    {y : ℂ × ℂ} (hy : y ∈ e.target) (hd : e.symm y ∈ markedPeriodDomain) :
    AnalyticAt ℂ (markedPeriodMatrix ∘ e.symm) y := by
  have h : AnalyticAt ℂ markedPeriodMatrix (e.symm y) :=
    markedPeriodMatrix_analyticAt ⟨e.symm y, hd⟩
  exact h.comp (periodLatticeCoordinateChart_analyticAt_symm e he hy hd)

/-- A holomorphic lattice chart with the specified normalized marking at
the central fiber. -/
theorem exists_analyticMarkedPeriodChart (τ : ℍ) :
    let P := nomePeriodPair τ
    let b := (P.g₂, P.g₃)
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ ∃ hb : b ∈ U, ∃ a : (ℂ × ℂ) → ℂ × ℂ,
      (∀ x ∈ U, a x ∈ markedPeriodDomain) ∧
      (∀ x ∈ U, periodLatticeCoordinateMap (a x) = x) ∧
      a b = (1, (τ : ℂ)) ∧
      (∀ x ∈ U, AnalyticAt ℂ a x) ∧
      (∀ x ∈ U, AnalyticAt ℂ (markedPeriodMatrix ∘ a) x) := by
  dsimp only
  let p : markedPeriodDomain := ⟨(1, (τ : ℂ)), one_ne_zero, τ.im_pos⟩
  obtain ⟨e, he, hp⟩ := exists_periodLatticeCoordinateChart τ
  let U := e '' (e.source ∩ markedPeriodDomain)
  have hu : U = e.target ∩ e.symm ⁻¹' markedPeriodDomain :=
    e.image_source_inter_eq' _
  have hp' : e p.1 = ((nomePeriodPair τ).g₂, (nomePeriodPair τ).g₃) := by
    rw [show e p.1 = periodLatticeCoordinateMap p.1 from congrFun he _,
      periodLatticeCoordinateMap_eq_markedInvariants, markedPeriodPair_at_normalized]
  have hb : ((nomePeriodPair τ).g₂, (nomePeriodPair τ).g₃) ∈ U :=
    ⟨p.1, ⟨hp, p.2⟩, hp'⟩
  have hd {x : ℂ × ℂ} (hx : x ∈ U) : x ∈ e.target ∧ e.symm x ∈ markedPeriodDomain := by
    change x ∈ e.target ∩ e.symm ⁻¹' markedPeriodDomain
    rw [← hu]
    exact hx
  refine ⟨U, e.isOpen_image_source_inter isOpen_markedPeriodDomain, hb,
    e.symm, fun x hx => (hd hx).2, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (congrFun he _).symm.trans (e.right_inv (hd hx).1)
  · rw [← hp']
    exact e.left_inv hp
  · intro x hx
    exact periodLatticeCoordinateChart_analyticAt_symm e he (hd hx).1 (hd hx).2
  · intro x hx
    exact markedPeriodMatrix_analyticAt_chart e he (hd hx).1 (hd hx).2

end Bertrand325
