module

public import Bertrand325.LevelCenterCoordinates
public import Bertrand325.KummerGeometricPresentation

@[expose] public noncomputable section

namespace Bertrand325

open Matrix AlgebraicGeometry
open scoped UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate OAI.NumberTheory.Transcendence.IteratedPeriods
open OAI.NumberTheory.Transcendence.Cell

theorem joint_periodBound_from_levelCoframes {E : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] {k r : ℕ} {I : E} {hI : I ^ 2 = -1}
    {τ : Fin (k + 1) → ℍ} (A : LevelEllipticCoframeChart I hI τ) (L : Fin r → ℂ)
    (hS : LogarithmicIndependence)
    (hOAI : OpenAIComparison76iiGeometric)
    (hPG : ConstantCohomologyFrame comparisonDyadicPrime
      (kummerCohomologyData (ellipticLevelHall E I hI τ) L))
    (hτ : ∀ i, IsAlgebraic ℚ (nome (τ i)))
    (hind : Pairwise (fun i j => ¬ MultiplicativelyDependent (nome (τ i)) (nome (τ j))))
    (hL : LinearIndependent ℚ (Option.elim' theta L))
    (hspan : ∀ i, theta * (τ i : ℂ) ∈ Submodule.span ℚ (Set.range (Option.elim' theta L))) :
    zdim ((ellipticKummerTateComputedSys τ L).mt id :
      Set (GL (ellipticKummerSumIndex (Fin r) (k + 1) ⊕ Option Empty) ℂ)) ≤
      (Algebra.trdeg ComplexAlgebraicNumbers (IntermediateField.adjoin ComplexAlgebraicNumbers
        (Set.range (ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i)))))).toNat := by
  obtain ⟨ht, hno⟩ := period_exclusions_of_logarithmicIndependence τ hS hτ hind
  have hGeom := jointCohomologyData_isGeometric (fun i => (A.frame i).data)
    (kummerCohomologyData (ellipticLevelHall E I hI τ) L)
    (fun i => UnitGeometricCoframe.top (A.frame i)) (UnitGeometricCoframe.constant hPG)
  apply periodGroup_bound_of_comparisonChart τ L hspan hOAI (A.comparisonChart L)
    hGeom (A.center L) (A.readout L) (A.center_readout L) (A.readout_graph L)
    (A.readout_finite_fiber L) (A.center_coordinates_algebraic L)
  rw [A.center_hodge, ellipticKummerTateComputedSys_mt_zdim τ L ht hno hL]
  have h := mt_zdim_sum_left_le (ellipticKummerSumMHS τ L).dual
    ((CohomologyFrameData.tate (ellipticLevelHall E I hI τ) 1).fiber
      (ellipticLevelHall E I hI τ).zero)
  rw [mt_zdim_of_dual, ellipticKummerSumMHS_mt_zdim τ L ht hno hL] at h
  exact h

theorem mainStatement_from_geometry
    [Resolution] [Geo.Comparison] [HBFinite] [KunB] [Cell.Frames.Existence] [Example.DlogTheory]
    [ArchTheory] [ArtinKit] [Gm.PeriodDlog]
    (transfer : TopAffine.SuspensionTransfer) (hOAI : OpenAIComparison76iiGeometric)
    (hLevel : ∀ (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] {n : ℕ}
      (I : E) (hI : I ^ 2 = -1) (τ : Fin n → ℍ),
      Nonempty (LevelEllipticCoframeChart I hI τ)) :
    MainStatement := by
  have hS := logarithmicIndependence_of_comparison transfer hOAI
  apply main_of_representative_jet_independence
  apply representative_jet_independence_of_periodGroup_bound hS
  intro n r τ L ht hind hL hA hspan
  obtain ⟨E, hE, I, a, hI, ha, _⟩ := exists_kummerCoefficientField L hL hA
  letI : FiniteDimensional ℚ E := hE
  have hI' : I ^ 2 = -1 := Subtype.ext (by
    change ((I : E) : ℂ) ^ 2 = -1
    rw [hI, Complex.I_sq])
  obtain ⟨A⟩ := hLevel E I hI' τ
  have hP := kummerCohomologyData_constant (H := ellipticLevelHall E I hI' τ) transfer a L hL
    (fun j => (ha j).symm)
  exact joint_periodBound_from_levelCoframes A L hS hOAI hP ht hind hL hspan

end Bertrand325
