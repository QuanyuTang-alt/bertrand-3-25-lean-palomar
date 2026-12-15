module

public import Bertrand325.KummerPointComparison
public import Bertrand325.BettiDeRhamEtaleNatural
public import Bertrand325.KummerMergedNativeCoframe
public import Bertrand325.KummerCoefficientField
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Gm

@[expose] public noncomputable section

namespace Bertrand325

open Matrix AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.IteratedPeriods
open PeriodBounds MarkedSystems Cell

variable {H : Hall} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem transportFrameRule
    {K : IntermediateField ℚ ℂ} {p : Nat.Primes} {m : Type}
    [Fintype m] [DecidableEq m] {X Y : Cell (SchFT K)} {r : ℤ}
    (h : X = Y) (F : Y.Frames (algebraMap K ℂ) r m) :
    ∃ G : X.Frames (algebraMap K ℂ) r m,
      (bettiDeRhamEtale K p).obj G = (bettiDeRhamEtale K p).obj F := by
  subst Y
  exact ⟨F, rfl⟩

/-- The fixed coframe afforded by the simultaneous Kummer subquotient. -/
theorem kummerCohomologyData_constant
    [Resolution] [Geo.Comparison] [HBFinite] [KunB] [Frames.Existence] [Example.DlogTheory]
    [ArchTheory] [ArtinKit] [Gm.PeriodDlog]
    (transfer : TopAffine.SuspensionTransfer) (a : ι → H.Eˣ) (L : ι → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L))
    (hExp : ∀ i, Complex.exp (L i) = algebraMap H.E ℂ (a i)) :
    ConstantCohomologyFrame comparisonDyadicPrime (kummerCohomologyData H L) := by
  let p := comparisonDyadicPrime
  let R := bettiDeRhamEtale H.E p
  letI : NumberField H.E := {
    to_charZero := inferInstance
    to_finiteDimensional := Hall.finite H }
  let hR : R.Natural := bettiDeRhamEtale_natural H.E p (nf_le_qbar H.E)
  obtain ⟨S, M, k, b, c, ha, _, hd, hU, _, _, _, hP, hT, hSQ⟩ :=
    existsNativeMergedKummerCoframe R hR (Gm.frames (algebraMap H.E ℂ))
      transfer a L hL hExp (algebraMap H.E H.A)
  have hX : Cell.single M.toSnPair.U = Cell.single S.space := congrArg Cell.single hU
  obtain ⟨F, hF⟩ := transportFrameRule (p := p) hX c
  refine ⟨M.toSnPair, 2, Fin k, inferInstance, inferInstance, F, Gm.frames (algebraMap H.E ℂ), 1, R.obj b, ?_, ?_, ?_, ?_, ?_⟩
  · change IsAffineHom M.U.π
    rw [hU]
    letI : IsAffine S.space.X := ha
    infer_instance
  · change ∀ z, M.U.π.rdim z = 2
    rw [hU]
    exact hd
  · change (R.obj b).Subquotient (((bettiDeRhamEtale H.E p).obj F).tateTwist
      (R.obj (Gm.frames (algebraMap H.E ℂ))).dual 1)
    rw [hF]
    exact hSQ
  · intro s
    change glDual (kummerComputedComparison L) = b.period
    rw [← show b.hsys.dual.P = kummerComputedComparison L from hP]
    exact glDual_glDual _
  · intro s t
    rw [kummerCohomologyData, MHS.dual_action]
    change glDual ((kummerComputedMHS L).action t) = b.hod t
    rw [← hT t]
    exact glDual_glDual _

theorem logarithmicIndependence_of_comparison
    [Resolution] [Geo.Comparison] [HBFinite] [KunB] [Frames.Existence] [Example.DlogTheory]
    [ArchTheory] [ArtinKit] [Gm.PeriodDlog]
    (transfer : TopAffine.SuspensionTransfer) (hOAI : OpenAIComparison76iiGeometric) :
    LogarithmicIndependence := by
  apply logarithmicIndependence_of_tate_log
  intro n L hL hA
  obtain ⟨E, hE, _, a, _, ha, _⟩ := exists_kummerCoefficientField L hL hA
  letI : FiniteDimensional ℚ E := hE
  have h := kummer_log_algebraicIndependent (E := E) hOAI L hL
    (kummerCohomologyData_constant (H := Hall.onField E) transfer a L hL (fun i => (ha i).symm))
  exact AlgebraicIndependent.restrictScalars (algebraMap ℚ ComplexAlgebraicNumbers).injective h

end Bertrand325
