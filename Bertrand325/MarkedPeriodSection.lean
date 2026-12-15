module

public import Bertrand325.PeriodCoordinateChart
public import Bertrand325.ScaledEllipticComparison
public import Bertrand325.EllipticPeriodGraph

@[expose] public noncomputable section

namespace Bertrand325

open UpperHalfPlane ModularForm EisensteinSeries
open scoped UpperHalfPlane Manifold Topology

/-- The marked parameters have a nonzero scale and an oriented period ratio. -/
def markedPeriodDomain : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ 0 < p.2.im}

theorem isOpen_markedPeriodDomain : IsOpen markedPeriodDomain :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))

/-- The actual marked lattice over a point in the scale and ratio domain. -/
def markedPeriodPair (p : markedPeriodDomain) : PeriodPair :=
  scaledPeriodPair p.1.1 p.2.1 (ofComplex p.1.2)

theorem periodLatticeCoordinateMap_eq_markedInvariants (p : markedPeriodDomain) :
    periodLatticeCoordinateMap p.1 = ((markedPeriodPair p).g₂, (markedPeriodPair p).g₃) := by
  rw [markedPeriodPair, scaledPeriodPair_g2, scaledPeriodPair_g3]
  simp only [periodLatticeCoordinateMap, weightFourScale, weightSixScale, div_eq_mul_inv]
  congr 1 <;> ring

theorem markedPeriodPair_at_normalized (τ : ℍ) :
    markedPeriodPair ⟨(1, (τ : ℂ)), one_ne_zero, τ.im_pos⟩ = nomePeriodPair τ := by
  simp only [markedPeriodPair, ofComplex_apply]
  unfold scaledPeriodPair nomePeriodPair
  simp

theorem markedPeriodPair_periods (p : markedPeriodDomain) :
    (markedPeriodPair p).ω₁ = p.1.1 ∧ (markedPeriodPair p).ω₂ = p.1.1 * p.1.2 := by
  rw [markedPeriodPair, ofComplex_apply_of_im_pos p.2.2]
  exact ⟨rfl, rfl⟩

theorem markedPeriodPair_first_quasiPeriod (p : markedPeriodDomain) :
    let P := markedPeriodPair p
    weierstrassQuasiPeriod P ⟨P.ω₁, P.ω₁_mem_lattice⟩ =
      p.1.1⁻¹ * ((1 / 3 : ℂ) * (Real.pi : ℂ) ^ 2 * E2 (ofComplex p.1.2)) := by
  dsimp only
  rw [markedPeriodPair, scaledQuasiPeriod_first]
  exact congrArg (fun z : ℂ => p.1.1⁻¹ * z) (nomeQuasiPeriod_first_eq_E2 _)

theorem markedPeriodPair_second_quasiPeriod (p : markedPeriodDomain) :
    let P := markedPeriodPair p
    weierstrassQuasiPeriod P ⟨P.ω₂, P.ω₂_mem_lattice⟩ =
      p.1.1⁻¹ * (p.1.2 * ((1 / 3 : ℂ) * (Real.pi : ℂ) ^ 2 *
        E2 (ofComplex p.1.2)) - theta) := by
  let τ := ofComplex p.1.2
  have hτ : (τ : ℂ) = p.1.2 := by
    rw [show τ = ofComplex p.1.2 from rfl, ofComplex_apply_of_im_pos p.2.2]
  have h := nome_legendre_relation τ
  rw [nomeQuasiPeriod_first_eq_E2] at h
  dsimp only
  rw [markedPeriodPair, scaledQuasiPeriod_second]
  apply congrArg (fun z : ℂ => p.1.1⁻¹ * z)
  let c : ℂ := (1 / 3 : ℂ) * (Real.pi : ℂ) ^ 2 * E2 τ
  let Q := nomePeriodPair τ
  let b := weierstrassQuasiPeriod Q ⟨Q.ω₂, Q.ω₂_mem_lattice⟩
  change (τ : ℂ) * c - b = theta at h
  change b = p.1.2 * c - theta
  calc
    b = (τ : ℂ) * c - theta := by linear_combination -h
    _ = p.1.2 * c - theta := congrArg (fun x => x * c - theta) hτ

/-- Locally, the two Weierstrass coefficients determine a continuous marked
period basis for the actual varying family. The central lattice is normalized. -/
theorem exists_markedPeriodSection (τ : ℍ) :
    let P := nomePeriodPair τ
    let b := (P.g₂, P.g₃)
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ ∃ hb : b ∈ U, ∃ Q : U → PeriodPair,
      (∀ x, ((Q x).g₂, (Q x).g₃) = x.1) ∧ Q ⟨b, hb⟩ = P ∧
        Continuous (fun x => ((Q x).ω₁, (Q x).ω₂)) := by
  dsimp only
  let p : markedPeriodDomain := ⟨(1, (τ : ℂ)), one_ne_zero, τ.im_pos⟩
  obtain ⟨e, he, hp⟩ := exists_periodLatticeCoordinateChart τ
  let U := e '' (e.source ∩ markedPeriodDomain)
  have heb : e p.1 = ((nomePeriodPair τ).g₂, (nomePeriodPair τ).g₃) := by
    rw [show e p.1 = periodLatticeCoordinateMap p.1 from congrFun he _,
      periodLatticeCoordinateMap_eq_markedInvariants, markedPeriodPair_at_normalized]
  have hb : ((nomePeriodPair τ).g₂, (nomePeriodPair τ).g₃) ∈ U :=
    ⟨p.1, ⟨hp, p.2⟩, heb⟩
  have hU : U = e.target ∩ e.symm ⁻¹' markedPeriodDomain :=
    e.image_source_inter_eq' _
  have hsub {y : ℂ × ℂ} (hy : y ∈ U) : y ∈ e.target ∩ e.symm ⁻¹' markedPeriodDomain := by
    rw [← hU]
    exact hy
  have hdom (x : U) : e.symm x.1 ∈ markedPeriodDomain := (hsub x.2).2
  let Q : U → PeriodPair := fun x => markedPeriodPair ⟨e.symm x.1, hdom x⟩
  refine ⟨U, e.isOpen_image_source_inter isOpen_markedPeriodDomain, hb, Q, ?_, ?_, ?_⟩
  · intro x
    have hx := hsub x.2
    change ((markedPeriodPair ⟨e.symm x.1, hdom x⟩).g₂,
      (markedPeriodPair ⟨e.symm x.1, hdom x⟩).g₃) = x.1
    rw [← periodLatticeCoordinateMap_eq_markedInvariants,
      ← congrFun he (e.symm x.1), e.right_inv hx.1]
  · have hpt : (⟨e.symm ((nomePeriodPair τ).g₂, (nomePeriodPair τ).g₃),
        hdom ⟨_, hb⟩⟩ : markedPeriodDomain) = p := by
      apply Subtype.ext
      change e.symm ((nomePeriodPair τ).g₂, (nomePeriodPair τ).g₃) = p.1
      rw [← heb]
      exact e.left_inv hp
    change markedPeriodPair _ = nomePeriodPair τ
    rw [hpt, markedPeriodPair_at_normalized]
  · have hc : Continuous (fun x : U => e.symm x.1) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have hx := hsub x.2
      exact (e.continuousAt_symm hx.1).comp continuous_subtype_val.continuousAt
    have heq : (fun x => ((Q x).ω₁, (Q x).ω₂)) =
        fun x : U => ((e.symm x.1).1, (e.symm x.1).1 * (e.symm x.1).2) := by
      funext x
      obtain ⟨h₁, h₂⟩ := markedPeriodPair_periods ⟨e.symm x.1, hdom x⟩
      exact Prod.ext h₁ h₂
    rw [heq]
    exact hc.fst.prodMk (hc.fst.mul hc.snd)

end Bertrand325
