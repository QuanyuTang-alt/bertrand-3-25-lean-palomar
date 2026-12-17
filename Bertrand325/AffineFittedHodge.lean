module

public import Bertrand325.AffineWeierstrassMarkedHodge
public import Bertrand325.CalibratedFitsPeriod
public import Bertrand325.NativeFittingGauge

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

variable {A k : Type} [CommRing A] [Field k] {s : ShortWeierstrassModel k}
variable {σ : k →+* ℂ} {t : A →+* k} {X : Cell (SchFT A)}
variable [Geo.Mixed] [Cell.Frames.PeriodBC]

/-- The known comparison matrix in the chosen integral marking suffices
to identify its actual affine Hodge structure. -/
theorem fitsMHS_of_fittedAffinePeriod
    {u : Cell.Along (AffineWeierstrassCell s) X (Sp.map t)} (hu : u.IsCart)
    (e : (Sp.map t).pt (Sp.pt σ) = Sp.pt (σ.comp t))
    (b : Basis (Fin 2) ℚ (X.HB (Sp.pt (σ.comp t)) ℚ 1))
    (d : Fin 2 → X.HN 1)
    (a : Basis (Fin 2) k ((AffineWeierstrassCell s).HD 1))
    (ha : IsAffineNormalizedBasis s a)
    (hRel : CalibratedDeRhamCoordinates u d a)
    (P : GL (Fin 2) ℂ) (hP : FitsPeriod (Sp.pt (σ.comp t)) b d P)
    (τ : UpperHalfPlane) {c : ℂ} (hc : c ≠ 0)
    (hcol : P.val *ᵥ (Pi.single 0 1) = c • (![1, (τ : ℂ)] : Fin 2 → ℂ)) :
    FitsMHS (Sp.pt (σ.comp t)) b (ellipticComputedMHS τ).dual := by
  let r : (AffineWeierstrassCell s).Frames σ 1 (Fin 2) :=
    ⟨b.map (hu.pullBEquiv ℚ 1 e), a⟩
  have hb (j) : u.pullB ℚ 1 e (b j) = r.b j := by
    change _ = (b.map (hu.pullBEquiv ℚ 1 e)) j
    rw [Basis.map_apply]
    rfl
  have hCoords : CalibratedDeRhamCoordinates u d r.d := hRel
  have hFit : FitsPeriod (Sp.pt (σ.comp t)) b d (r.period⁻¹) :=
    fitsPeriod_of_calibratedCoeffs (s := s) (σ := σ) (t := t) (X := X) (u := u)
      hu e b d r hb hCoords
  have hEq : r.period⁻¹ = P := fittedGauge_unique b d _ _ hFit hP
  have hcol' : (r.period⁻¹).val *ᵥ (Pi.single 0 1) =
      c • (![1, (τ : ℂ)] : Fin 2 → ℂ) := by
    rw [hEq]
    exact hcol
  have hr : IsAffineNormalizedBasis s r.d := ha
  exact @fitsMHS_of_scaled_affineWeierstrassFrame k _ s σ _ A _ X t u hu e b r hb hr τ c hc hcol'


/-- Apply the fitted affine Hodge theorem at a specified complex point. -/
theorem fitsMHS_of_fittedAffinePeriod_at
    {u : Cell.Along (AffineWeierstrassCell s) X (Sp.map t)} (hu : u.IsCart)
    (p : (Sp A).pt ℂ) (hp : p = Sp.pt (σ.comp t))
    (e : (Sp.map t).pt (Sp.pt σ) = p)
    (b : Basis (Fin 2) ℚ (X.HB p ℚ 1)) (d : Fin 2 → X.HN 1)
    (a : Basis (Fin 2) k ((AffineWeierstrassCell s).HD 1))
    (ha : IsAffineNormalizedBasis s a)
    (hRel : CalibratedDeRhamCoordinates u d a)
    (P : GL (Fin 2) ℂ) (hP : FitsPeriod p b d P)
    (τ : UpperHalfPlane) {c : ℂ} (hc : c ≠ 0)
    (hcol : P.val *ᵥ (Pi.single 0 1) = c • (![1, (τ : ℂ)] : Fin 2 → ℂ)) :
    FitsMHS p b (ellipticComputedMHS τ).dual := by
  subst p
  exact fitsMHS_of_fittedAffinePeriod hu e b d a ha hRel P hP τ hc hcol

end Bertrand325
