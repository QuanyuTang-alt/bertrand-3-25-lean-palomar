module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Fibers
public import OAI.NumberTheory.Transcendence.Cell.RelativePeriods

@[expose] public noncomputable section

open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

namespace Bertrand325

variable {K A : Type} [Field K] [CommRing A]

/-- The period unit of a calibrated Cartesian specialization gives the
genuine relative, forward periods in the transported frame. -/
theorem fitsPeriod_of_calibratedCoeffs [Geo.Comparison] [Cell.Frames.PeriodBC]
    {s : ShortWeierstrassModel K} {σ : K →+* ℂ} {X : Cell (SchFT A)} {t : A →+* K}
    {u : Cell.Along (Cell.single (U s)) X (Sp.map t)} (hu : u.IsCart)
    (e : (Sp.map t).pt (Sp.pt σ) = Sp.pt (σ.comp t))
    (b : Basis (Fin 2) ℚ (X.HB (Sp.pt (σ.comp t)) ℚ 1))
    (d : Fin 2 → X.HN 1) (r : (Cell.single (U s)).Frames σ 1 (Fin 2))
    (hb : ∀ j, u.pullB ℚ 1 e (b j) = r.b j)
    (hd : ∀ j, (Cell.single (U s)).fromN 1 (u.pullN 1 (d j)) = r.d j) :
    FitsPeriod (Sp.pt (σ.comp t)) b d r.period⁻¹ := by
  have hB (v : Fin 2 → ℂ) : u.pullB ℂ 1 e (betti b v) = betti r.b v := by
    simp only [betti, Fintype.linearCombination_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
    rw [← hb]
    exact (u.postS_pullB 1 e (algebraMap ℚ ℂ).toAddMonoidHom (b j)).symm
  have hP (j : Fin 2) : X.periodN (σ.comp t) 1 (d j) = betti b ((r.period⁻¹).val.col j) := by
    apply (hu.bijective_pullB ℂ 1 e).injective
    have hN : (Cell.single (U s)).periodN σ 1 (u.pullN 1 (d j)) =
        u.pullB ℂ 1 e (X.periodN (σ.comp t) 1 (d j)) := u.periodN_pullN rfl (d j)
    rw [← hN, Cell.periodN_field, hd, hB]
    exact r.period_d j
  intro k' _ σ' a Y v e' _ j
  have he : σ'.comp a = σ.comp t :=
    Sp.ptEquiv.symm.injective ((Geo.hol_pt_comp rfl).symm.trans e')
  rw [← Cell.periodN_field, v.periodN_pullN he, hP]

end Bertrand325
