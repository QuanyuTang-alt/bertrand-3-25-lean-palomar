module

public import Bertrand325.AffineWeierstrassHodgeFiltration
public import Bertrand325.EllipticCohomologyMHS
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandAffineProperInvariant
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandFiberHodgeCoordinates
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandAffinePanelBridge

@[expose] public noncomputable section

open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

namespace Bertrand325

variable {k : Type} [Field k] {s : ShortWeierstrassModel k} {σ : k →+* ℂ}

/-- The same genuine calibrated affine frame used in the period computation
has the calculated untwisted mixed Hodge structure on every Cartesian model
of this marked family fiber. -/
theorem fitsMHS_of_scaled_affineWeierstrassFrame [Geo.Mixed]
    {A : Type} [CommRing A] {X : Cell (SchFT A)} {t : A →+* k}
    {u : Cell.Along (AffineWeierstrassCell s) X (Sp.map t)} (hu : u.IsCart)
    (e : (Sp.map t).pt (Sp.pt σ) = Sp.pt (σ.comp t))
    (b : Basis (Fin 2) ℚ (X.HB (Sp.pt (σ.comp t)) ℚ 1))
    (r : (AffineWeierstrassCell s).Frames σ 1 (Fin 2))
    (hb : ∀ j, u.pullB ℚ 1 e (b j) = r.b j)
    (hr : IsAffineNormalizedBasis s r.d) (τ : UpperHalfPlane) {c : ℂ} (hc : c ≠ 0)
    (hper : (r.period⁻¹).val *ᵥ (Pi.single 0 1) = c • (![1, (τ : ℂ)] : Fin 2 → ℂ)) :
    FitsMHS (Sp.pt (σ.comp t)) b (ellipticComputedMHS τ).dual := by
  have hB : (u.pullB ℂ 1 e).comp (betti b) = r.B := by
    apply LinearMap.ext
    intro v
    change u.pullB ℂ 1 e (betti b v) = betti r.b v
    simp only [betti, Fintype.linearCombination_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
    rw [← hb]
    exact (u.postS_pullB 1 e (algebraMap ℚ ℂ).toAddMonoidHom (b j)).symm
  obtain ⟨ω, hω, hrestrict⟩ := exists_projective_invariant_restricting_to_affine s σ hr
  obtain ⟨hw, hf⟩ := affineHodge_all_filtrations_of_scaled_projective_invariant σ
    (Cell.singleMap (IteratedPeriods.EllipticCohomologyFrame.j s)) r τ hc hper ω hω hrestrict
  apply (fitsMHS_iff_cartesian_hodge_coordinates b u e hu _).mpr
  exact ⟨fun w => (ellipticComputedCohomology_W τ w).trans (by rw [hB, hw]),
    fun p => (ellipticComputedCohomology_F τ p).trans (by rw [hB, hf])⟩

end Bertrand325


#print axioms Bertrand325.fitsMHS_of_scaled_affineWeierstrassFrame
