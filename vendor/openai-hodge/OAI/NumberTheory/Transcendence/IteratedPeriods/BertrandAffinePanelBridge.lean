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

/-- The absolute cell of the smooth affine chart of a short Weierstrass model. -/
abbrev AffineWeierstrassCell {k : Type} [Field k] (s : ShortWeierstrassModel k) :=
  Cell.single (U s)

variable {k : Type} [Field k] {s : ShortWeierstrassModel k} {σ : k →+* ℂ}

/-- Inverting the measured de Rham-to-Betti period table gives the comparison
of the actual affine cell, in the cohomological convention. -/
theorem affineWeierstrassPeriod_eq_glDual
    (r : (AffineWeierstrassCell s).Frames σ 1 (Fin 2)) (Q : GL (Fin 2) ℂ)
    (hQ : (r.period⁻¹).val = (Q.val)ᵀ) :
    r.period = glDual Q := by
  apply inv_injective
  apply Units.ext
  exact hQ.trans (glDual_inv_val Q).symm

/-- The geometric family panel uses the forward periods. Identifying its
fiber's two frames with the affine frames transfers the transpose of the
homological table to `FitsPeriod`. -/
theorem fitsPeriod_of_affineWeierstrassFrame [Geo.Comparison] [Cell.Frames.PeriodBC]
    {A : Type} [CommRing A] {X : Cell (SchFT A)} {t : A →+* k}
    {u : Cell.Along (AffineWeierstrassCell s) X (Sp.map t)} (hu : u.IsCart)
    (e : (Sp.map t).pt (Sp.pt σ) = Sp.pt (σ.comp t))
    (b : Basis (Fin 2) ℚ (X.HB (Sp.pt (σ.comp t)) ℚ 1))
    (d : Fin 2 → X.HN 1) (r : (AffineWeierstrassCell s).Frames σ 1 (Fin 2))
    (hb : ∀ j, u.pullB ℚ 1 e (b j) = r.b j)
    (hd : ∀ j, (AffineWeierstrassCell s).fromN 1 (u.pullN 1 (d j)) = r.d j)
    (Q : GL (Fin 2) ℂ) (hQ : (r.period⁻¹).val = (Q.val)ᵀ) :
    FitsPeriod (Sp.pt (σ.comp t)) b d ((glDual Q)⁻¹) := by
  have hB (v : Fin 2 → ℂ) : u.pullB ℂ 1 e (betti b v) = betti r.b v := by
    simp only [betti, Fintype.linearCombination_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
    rw [← hb]
    exact (u.postS_pullB 1 e (algebraMap ℚ ℂ).toAddMonoidHom (b j)).symm
  have hP (j : Fin 2) : X.periodN (σ.comp t) 1 (d j) =
      betti b (((glDual Q)⁻¹).val.col j) := by
    apply (hu.bijective_pullB ℂ 1 e).injective
    have hN : (AffineWeierstrassCell s).periodN σ 1 (u.pullN 1 (d j)) =
        u.pullB ℂ 1 e (X.periodN (σ.comp t) 1 (d j)) :=
      u.periodN_pullN rfl (d j)
    rw [← hN, Cell.periodN_field, hd, hB, ← affineWeierstrassPeriod_eq_glDual r Q hQ]
    exact r.period_d j
  intro k' _ σ' a Y v e' _ j
  have he : σ'.comp a = σ.comp t :=
    Sp.ptEquiv.symm.injective ((Geo.hol_pt_comp rfl).symm.trans e')
  rw [← Cell.periodN_field, v.periodN_pullN he, hP]

end Bertrand325

#print axioms Bertrand325.fitsPeriod_of_affineWeierstrassFrame
