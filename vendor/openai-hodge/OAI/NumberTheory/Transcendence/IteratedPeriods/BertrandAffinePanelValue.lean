module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandAffinePanelBridge

@[expose] public noncomputable section

open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

namespace Bertrand325

variable {k : Type} [Field k] {s : ShortWeierstrassModel k} {σ : k →+* ℂ}

/-- Read the period matrix of a chosen geometric panel at the chosen fiber
by comparing the two frame realizations on the same Cartesian pullback. -/
theorem affinePanelValue_eq_of_fits [Geo.Comparison] [Cell.Frames.PeriodBC]
    {A : Type} [CommRing A] {X : Cell (SchFT A)} {t : A →+* k}
    {u : Cell.Along (AffineWeierstrassCell s) X (Sp.map t)} (hu : u.IsCart)
    (e : (Sp.map t).pt (Sp.pt σ) = Sp.pt (σ.comp t))
    (b : Basis (Fin 2) ℚ (X.HB (Sp.pt (σ.comp t)) ℚ 1))
    (d : Fin 2 → X.HN 1) (r : (AffineWeierstrassCell s).Frames σ 1 (Fin 2))
    (hb : ∀ j, u.pullB ℚ 1 e (b j) = r.b j)
    (hd : ∀ j, (AffineWeierstrassCell s).fromN 1 (u.pullN 1 (d j)) = r.d j)
    (Q : GL (Fin 2) ℂ) (hQ : (r.period⁻¹).val = Q.valᵀ)
    {P : GL (Fin 2) ℂ} (hP : FitsPeriod (Sp.pt (σ.comp t)) b d P) :
    P = (glDual Q)⁻¹ := by
  have hB (v : Fin 2 → ℂ) : u.pullB ℂ 1 e (betti b v) = r.B v := by
    change u.pullB ℂ 1 e (betti b v) = betti r.b v
    simp only [betti, Fintype.linearCombination_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
    rw [← hb]
    exact (u.postS_pullB 1 e (algebraMap ℚ ℂ).toAddMonoidHom (b j)).symm
  have h : FitsPeriod (Sp.pt (σ.comp t)) b d ((glDual Q)⁻¹) :=
    fitsPeriod_of_affineWeierstrassFrame hu e b d r hb hd Q hQ
  apply Units.ext
  ext i j
  have heq := (hP (k := k) σ u e hu j).trans (h (k := k) σ u e hu j).symm
  simp only [hB] at heq
  exact congrFun (r.bijective_B.injective heq) i

end Bertrand325

#print axioms Bertrand325.affinePanelValue_eq_of_fits
