module

public import OAI.NumberTheory.Transcendence.Deep.Artin.BettiProof
import OAI.NumberTheory.Transcendence.Eff.DNF
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.Analytic.PuncturedProof
import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeVanishing
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegularProof
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BuildComparison
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.Geo.Deligne.GeometryAssembly
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
public import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurityProof
public import OAI.NumberTheory.Transcendence.Geo.Log.ComparisonProof
public import OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof
import OAI.NumberTheory.Transcendence.Geo.Log.EvalProof
import OAI.NumberTheory.Transcendence.Geo.Log.OpenProof
import OAI.NumberTheory.Transcendence.Geo.Log.ResidueProof
public import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Geo.QC.GAGAProof
import OAI.NumberTheory.Transcendence.Geo.QC.Projective
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
public import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFiniteProof

/-! Native comparison producers from upstream GeometricPeriodFields. -/

public section

private theorem OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.bertrandNative :
    OAI.NumberTheory.Transcendence.Analytic.FilteredComparison :=
  @OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.assemblyStep

theorem OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.bertrandNative :
    OAI.NumberTheory.Transcendence.LogSch.DivisorFacts :=
  @OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assemblyStep

private theorem OAI.NumberTheory.Transcendence.SnPair.ResidueFacts.bertrandNative :
    OAI.NumberTheory.Transcendence.SnPair.ResidueFacts :=
  @OAI.NumberTheory.Transcendence.SnPair.assemblyStepResidue
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.bertrandNative)

private theorem OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation.bertrandNative :
    OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation :=
  @OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation.assemblyStep

theorem OAI.NumberTheory.Transcendence.Analytic.LogPurity.bertrandNative :
    OAI.NumberTheory.Transcendence.Analytic.LogPurity :=
  @OAI.NumberTheory.Transcendence.Analytic.LogPurity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.bertrandNative)
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.bertrandNative)
    (@OAI.NumberTheory.Transcendence.SnPair.ResidueFacts.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation.bertrandNative)

private theorem OAI.NumberTheory.Transcendence.QC.CohFinite.bertrandNative.{«u»} :
    OAI.NumberTheory.Transcendence.QC.CohFinite.{«u»} :=
  @OAI.NumberTheory.Transcendence.QC.CohFinite.assemblyStep.{«u»}

private theorem OAI.NumberTheory.Transcendence.LogFam.EvalFacts.bertrandNative :
    OAI.NumberTheory.Transcendence.LogFam.EvalFacts :=
  @OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assemblyStep
    (@OAI.NumberTheory.Transcendence.QC.CohFinite.bertrandNative.{0})

private theorem OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.bertrandNative :
    OAI.NumberTheory.Transcendence.Analytic.RungeVanishing :=
  @OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.assemblyStep

private theorem OAI.NumberTheory.Transcendence.QC.GAGA.bertrandNative :
    OAI.NumberTheory.Transcendence.QC.GAGA :=
  @OAI.NumberTheory.Transcendence.QC.GAGA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.bertrandNative)

private theorem OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.bertrandNative :
    OAI.NumberTheory.Transcendence.Geo.LogOpenComparison :=
  @OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.bertrandNative)

theorem OAI.NumberTheory.Transcendence.Geo.LogComparison.bertrandNative :
    OAI.NumberTheory.Transcendence.Geo.LogComparison :=
  @OAI.NumberTheory.Transcendence.Geo.LogComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.bertrandNative)
    (@OAI.NumberTheory.Transcendence.LogFam.EvalFacts.bertrandNative)
    (@OAI.NumberTheory.Transcendence.QC.GAGA.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.bertrandNative)

theorem OAI.NumberTheory.Transcendence.Resolution.bertrandNative :
    OAI.NumberTheory.Transcendence.Resolution :=
  @OAI.NumberTheory.Transcendence.Resolution.assemblyStep

private theorem OAI.NumberTheory.Transcendence.Effective.EffQE.bertrandNative :
    OAI.NumberTheory.Transcendence.Effective.EffQE :=
  @OAI.NumberTheory.Transcendence.Effective.EffQE.assemblyStep

private theorem OAI.NumberTheory.Transcendence.Geo.SA.QE.bertrandNative :
    OAI.NumberTheory.Transcendence.Geo.SA.QE :=
  @OAI.NumberTheory.Transcendence.Effective.DNF.assemblyStepQE
    (@OAI.NumberTheory.Transcendence.Effective.EffQE.bertrandNative)

theorem OAI.NumberTheory.Transcendence.Geo.SATopology.bertrandNative :
    OAI.NumberTheory.Transcendence.Geo.SATopology :=
  @OAI.NumberTheory.Transcendence.Geo.SATopology.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.SA.QE.bertrandNative)

theorem OAI.NumberTheory.Transcendence.Betti.AnRegular.bertrandNative :
    OAI.NumberTheory.Transcendence.Betti.AnRegular :=
  @OAI.NumberTheory.Transcendence.Betti.AnRegular.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.SATopology.bertrandNative)

theorem OAI.NumberTheory.Transcendence.TopSite.LocalSlice.bertrandNative.{«a», «b»} :
    OAI.NumberTheory.Transcendence.TopSite.LocalSlice.{«a», «b»} :=
  @OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assemblyStep.{«a», «b»}

theorem OAI.NumberTheory.Transcendence.BettiExcision.bertrandNative :
    OAI.NumberTheory.Transcendence.BettiExcision :=
  @OAI.NumberTheory.Transcendence.BettiExcision.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.bertrandNative)
    (@OAI.NumberTheory.Transcendence.TopSite.LocalSlice.bertrandNative.{0, 0})

private theorem OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.bertrandNative :
    OAI.NumberTheory.Transcendence.Deligne.RatioBlowup :=
  @OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.assemblyStep

private theorem OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs.bertrandNative :
    OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs :=
  @OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs.assemblyStep

private theorem OAI.NumberTheory.Transcendence.Deligne.ValDensity.bertrandNative :
    OAI.NumberTheory.Transcendence.Deligne.ValDensity :=
  @OAI.NumberTheory.Transcendence.Deligne.ValDensity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Resolution.bertrandNative)
    (@OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs.bertrandNative)

private theorem OAI.NumberTheory.Transcendence.Geo.DRComparison.bertrandNative :
    OAI.NumberTheory.Transcendence.Geo.DRComparison :=
  @OAI.NumberTheory.Transcendence.Geo.DRComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.LogPurity.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Geo.LogComparison.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Resolution.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.bertrandNative)
    (@OAI.NumberTheory.Transcendence.BettiExcision.bertrandNative)
    (@OAI.NumberTheory.Transcendence.TopSite.LocalSlice.bertrandNative.{0, 0})
    (@OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Deligne.ValDensity.bertrandNative)

theorem OAI.NumberTheory.Transcendence.ZigComparison.bertrandNative :
    OAI.NumberTheory.Transcendence.ZigComparison :=
  @OAI.NumberTheory.Transcendence.ZigComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.bertrandNative)

theorem OAI.NumberTheory.Transcendence.Cell.HBFinite.bertrandNative :
    OAI.NumberTheory.Transcendence.Cell.HBFinite :=
  @OAI.NumberTheory.Transcendence.Cell.HBFinite.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.bertrandNative)

theorem OAI.NumberTheory.Transcendence.Geo.Comparison.bertrandNative :
    OAI.NumberTheory.Transcendence.Geo.Comparison :=
  @OAI.NumberTheory.Transcendence.Geo.Comparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.DRComparison.bertrandNative)
    (@OAI.NumberTheory.Transcendence.ZigComparison.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Cell.HBFinite.bertrandNative)

theorem OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered.bertrandNative :
    OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered :=
  @OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.LogPurity.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Geo.LogComparison.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Deligne.ValDensity.bertrandNative)

#print axioms OAI.NumberTheory.Transcendence.Geo.Comparison.bertrandNative
