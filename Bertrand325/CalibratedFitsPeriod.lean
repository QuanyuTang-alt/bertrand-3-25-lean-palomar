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

private theorem fitsPeriod_of_relative_period
    [Geo.Comparison] {ρ : A →+* ℂ} {X : Cell (SchFT A)}
    {b : Basis (Fin 2) ℚ (X.HB (Sp.pt ρ) ℚ 1)}
    {d : Fin 2 → X.HN 1} {P : GL (Fin 2) ℂ}
    (h : ∀ j, X.periodN ρ 1 (d j) = betti b (P.val.col j)) :
    FitsPeriod (Sp.pt ρ) b d P := by
  intro k _ σ a Y v e _ j
  have he : σ.comp a = ρ :=
    Sp.ptEquiv.symm.injective ((Geo.hol_pt_comp rfl).symm.trans e)
  calc
    _ = v.pullB ℂ 1 e (X.periodN ρ 1 (d j)) :=
      congrArg (v.pullB ℂ 1 e) (h j).symm
    _ = Y.periodN σ 1 (v.pullN 1 (d j)) := (v.periodN_pullN he (d j)).symm
    _ = _ := Cell.periodN_field σ _

/-- Matching the relative de Rham classes to the chosen fiber basis. -/
def CalibratedDeRhamCoordinates
    {X : Cell (SchFT A)} {Y : Cell (SchFT K)} {t : A →+* K}
    (u : Cell.Along Y X (Sp.map t)) (d : Fin 2 → X.HN 1)
    (b : Basis (Fin 2) K (Y.HD 1)) : Prop :=
  ∀ j, Y.fromN 1 (u.pullN 1 (d j)) = b j

private theorem relative_period_matches_frame
    [Geo.Comparison] [Cell.Frames.PeriodBC]
    {σ : K →+* ℂ} {X : Cell (SchFT A)} {Y : Cell (SchFT K)} {t : A →+* K}
    {u : Cell.Along Y X (Sp.map t)} (hu : u.IsCart)
    (e : (Sp.map t).pt (Sp.pt σ) = Sp.pt (σ.comp t))
    (b : Basis (Fin 2) ℚ (X.HB (Sp.pt (σ.comp t)) ℚ 1))
    (d : Fin 2 → X.HN 1) (r : Y.Frames σ 1 (Fin 2)) (j : Fin 2)
    (hb : ∀ v, u.pullB ℂ 1 e (betti b v) = betti r.b v)
    (hd : CalibratedDeRhamCoordinates u d r.d) :
    X.periodN (σ.comp t) 1 (d j) = betti b ((r.period⁻¹).val.col j) := by
  apply (hu.bijective_pullB ℂ 1 e).injective
  have hN := (u.periodN_pullN (s := σ.comp t) (t := σ) rfl (d j)).symm
  have hF := Cell.periodN_field σ (u.pullN 1 (d j))
  have hD := congrArg (Y.period σ 1) (hd j)
  have hFrame : Y.period σ 1 (r.d j) = betti r.b ((r.period⁻¹).val.col j) :=
    r.period_d j
  exact hN.trans (hF.trans (hD.trans (hFrame.trans (hb ((r.period⁻¹).val.col j)).symm)))

/-- The period unit of a calibrated Cartesian specialization gives the
genuine relative, forward periods in the transported frame. -/
theorem fitsPeriod_of_calibratedCoeffs [Geo.Comparison] [Cell.Frames.PeriodBC]
    {s : ShortWeierstrassModel K} {σ : K →+* ℂ} {X : Cell (SchFT A)} {t : A →+* K}
    {u : Cell.Along (Cell.single (U s)) X (Sp.map t)} (hu : u.IsCart)
    (e : (Sp.map t).pt (Sp.pt σ) = Sp.pt (σ.comp t))
    (b : Basis (Fin 2) ℚ (X.HB (Sp.pt (σ.comp t)) ℚ 1))
    (d : Fin 2 → X.HN 1) (r : (Cell.single (U s)).Frames σ 1 (Fin 2))
    (hb : ∀ j, u.pullB ℚ 1 e (b j) = r.b j)
    (hd : CalibratedDeRhamCoordinates u d r.d) :
    FitsPeriod (Sp.pt (σ.comp t)) b d r.period⁻¹ := by
  have hB (v : Fin 2 → ℂ) : u.pullB ℂ 1 e (betti b v) = betti r.b v := by
    simp only [betti, Fintype.linearCombination_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
    rw [← hb]
    exact (u.postS_pullB 1 e (algebraMap ℚ ℂ).toAddMonoidHom (b j)).symm
  apply fitsPeriod_of_relative_period
  intro j
  exact relative_period_matches_frame (K := K) (A := A) (σ := σ)
    (X := X) (Y := Cell.single (U s)) (t := t) (u := u) hu e b d r j hB hd

end Bertrand325
