module

public import OAI.NumberTheory.Transcendence.Curves.Connectivity
public import OAI.NumberTheory.Transcendence.Curves.Cover.Descent
public import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
public import OAI.NumberTheory.Transcendence.Curves.Paths.Affine
public import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
public import OAI.NumberTheory.Transcendence.Curves.Paths.KillOne
public import OAI.NumberTheory.Transcendence.Curves.Shrink
public import OAI.NumberTheory.Transcendence.Deep.Artin.Curve
public import OAI.NumberTheory.Transcendence.Deep.Artin.Full
public import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof
public import OAI.NumberTheory.Transcendence.Deep.Artin.Proper
public import OAI.NumberTheory.Transcendence.Deep.Et.Coherence
public import OAI.NumberTheory.Transcendence.Deep.Et.IntegralBC
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalBC
public import OAI.NumberTheory.Transcendence.Deep.PBC.Devissage
public import OAI.NumberTheory.Transcendence.Deep.PBC.PointNorm
public import OAI.NumberTheory.Transcendence.Deep.PBC.ProperBC
public import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Arch
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ChartFacts
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Formula
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.HeightFacts
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Hyperplane
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.InductionProof
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Symbol
public import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
public import OAI.NumberTheory.Transcendence.Geo.An.EtaleStep
public import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
public import OAI.NumberTheory.Transcendence.Geo.Topos.ContinuityProof
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandNativeComparisonSupport

/-!
# Native Artin comparison support

The relevant proof assemblies in the pinned upstream sources.
-/

public section

private theorem OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts.bertrandKummer :
    OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts :=
  @OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts.assemblyStep

private theorem OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts.bertrandKummer :
    OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts :=
  @OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts.assemblyStep

private theorem OAI.NumberTheory.Transcendence.ResolutionInduction.bertrandKummer :
    OAI.NumberTheory.Transcendence.ResolutionInduction :=
  @OAI.NumberTheory.Transcendence.ResolutionInduction.assemblyStep
    (@OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Resolution.bertrandNative)

private theorem OAI.NumberTheory.Transcendence.SchFTInduction.bertrandKummer :
    OAI.NumberTheory.Transcendence.SchFTInduction :=
  @OAI.NumberTheory.Transcendence.SchFTInduction.assemblyStep
    (@OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Resolution.bertrandNative)
    (@OAI.NumberTheory.Transcendence.ResolutionInduction.bertrandKummer)

private theorem OAI.NumberTheory.Transcendence.Spread.BasicFacts.bertrandKummer.{«u»} :
    OAI.NumberTheory.Transcendence.Spread.BasicFacts.{«u»} :=
  @OAI.NumberTheory.Transcendence.Spread.BasicFacts.assemblyStep.{«u»}

private theorem OAI.NumberTheory.Transcendence.EtCoherence.bertrandKummer :
    OAI.NumberTheory.Transcendence.EtCoherence :=
  @OAI.NumberTheory.Transcendence.EtCoherence.assemblyStep
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.bertrandKummer.{0})

private theorem OAI.NumberTheory.Transcendence.SiteTower.Continuity.bertrandKummer.{«u», «v», «w», «a», «b»} :
    OAI.NumberTheory.Transcendence.SiteTower.Continuity.{«u», «v», «w», «a», «b»} :=
  @OAI.NumberTheory.Transcendence.SiteTower.Continuity.assemblyStep.{«u», «v», «w», «a», «b»}

private theorem OAI.NumberTheory.Transcendence.EtLocalBC.bertrandKummer.{«u»} :
    OAI.NumberTheory.Transcendence.EtLocalBC.{«u»} :=
  @OAI.NumberTheory.Transcendence.EtLocalBC.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.EtCoherence.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.bertrandKummer.{(0+1), (0+1), 0, «u», «u»})

private theorem OAI.NumberTheory.Transcendence.EtIntegralBC.bertrandKummer.{«u»} :
    OAI.NumberTheory.Transcendence.EtIntegralBC.{«u»} :=
  @OAI.NumberTheory.Transcendence.EtIntegralBC.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.EtLocalBC.bertrandKummer.{«u»})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.bertrandKummer.{(max (0+1) «u»)})

private theorem OAI.NumberTheory.Transcendence.EtRpushContinuous.bertrandKummer.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtRpushContinuous.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtRpushContinuous.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.EtLocalBC.bertrandKummer.{«u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.bertrandKummer.{(0+1), (0+1), «v», «u», «u»})

private theorem OAI.NumberTheory.Transcendence.EtCompareDevissage.bertrandKummer.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtCompareDevissage.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtCompareDevissage.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.bertrandKummer.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.bertrandKummer.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.bertrandKummer.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtRpushContinuous.bertrandKummer.{(max (0+1) «u»), (max (0+1) «u»)})

private theorem OAI.NumberTheory.Transcendence.EtCompareChow.bertrandKummer.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtCompareChow.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtCompareChow.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.bertrandKummer.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtRpushContinuous.bertrandKummer.{(max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.bertrandKummer.{(max (0+1) «u»)})

private theorem OAI.NumberTheory.Transcendence.StrictIntegral.bertrandKummer :
    OAI.NumberTheory.Transcendence.StrictIntegral :=
  @OAI.NumberTheory.Transcendence.StrictIntegral.assemblyStep

private theorem OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.bertrandKummer.{«u»} :
    OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.{«u»} :=
  @OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.StrictIntegral.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.EtCoherence.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.bertrandKummer.{0})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.bertrandKummer.{«u»})
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.bertrandKummer.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.bertrandKummer.{(0+1), (0+1), 0, 0, 0})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.bertrandKummer.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.bertrandKummer.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})

private theorem OAI.NumberTheory.Transcendence.EtProperBaseChange.bertrandKummer.{«u»} :
    OAI.NumberTheory.Transcendence.EtProperBaseChange.{«u»} :=
  @OAI.NumberTheory.Transcendence.Deep.PBC.assemblyStepPBC.{«u»}
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.bertrandKummer.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.EtCompareChow.bertrandKummer.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.bertrandKummer.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.bertrandKummer.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.bertrandKummer.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.bertrandKummer.{«u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.bertrandKummer.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.bertrandKummer.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})

private theorem OAI.NumberTheory.Transcendence.EtExcision.bertrandKummer.{«u»} :
    OAI.NumberTheory.Transcendence.EtExcision.{«u»} :=
  @OAI.NumberTheory.Transcendence.Et.assemblyStepExcision.{«u»}
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.bertrandKummer.{«u»})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.bertrandKummer.{«u»})

private theorem OAI.NumberTheory.Transcendence.EtaleAnFacts.bertrandKummer :
    OAI.NumberTheory.Transcendence.EtaleAnFacts :=
  @OAI.NumberTheory.Transcendence.EtaleAnFacts.assemblyStep

private theorem OAI.NumberTheory.Transcendence.EtBettiOneExists.bertrandKummer :
    OAI.NumberTheory.Transcendence.EtBettiOneExists :=
  @OAI.NumberTheory.Transcendence.EtBettiOneExists.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtaleAnFacts.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.ZigComparison.bertrandNative)

private theorem OAI.NumberTheory.Transcendence.EtHasLineSymbol.bertrandKummer :
    OAI.NumberTheory.Transcendence.EtHasLineSymbol :=
  @OAI.NumberTheory.Transcendence.EtHasLineSymbol.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtBettiOneExists.bertrandKummer)

private theorem OAI.NumberTheory.Transcendence.EtHasLineGenerator.bertrandKummer :
    OAI.NumberTheory.Transcendence.EtHasLineGenerator :=
  @OAI.NumberTheory.Transcendence.EtHasLineGenerator.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtExcision.bertrandKummer.{0})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.bertrandKummer.{0})
    (@OAI.NumberTheory.Transcendence.EtHasLineSymbol.bertrandKummer)

private theorem OAI.NumberTheory.Transcendence.EtHomotopy.bertrandKummer :
    OAI.NumberTheory.Transcendence.EtHomotopy :=
  @OAI.NumberTheory.Transcendence.EtHomotopy.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.bertrandKummer.{(0+1)})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.bertrandKummer.{0})
    (@OAI.NumberTheory.Transcendence.EtHasLineGenerator.bertrandKummer)

private theorem OAI.NumberTheory.Transcendence.Analytic.Connectivity.bertrandKummer :
    OAI.NumberTheory.Transcendence.Analytic.Connectivity :=
  @OAI.NumberTheory.Transcendence.Analytic.Connectivity.assemblyStep

private theorem OAI.NumberTheory.Transcendence.Curves.FreeLine.bertrandKummer :
    OAI.NumberTheory.Transcendence.Curves.FreeLine :=
  @OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine

private theorem OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.bertrandKummer.{«u»} :
    OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.{«u»} :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}

private theorem OAI.NumberTheory.Transcendence.Curves.Cover.RET.bertrandKummer :
    OAI.NumberTheory.Transcendence.Curves.Cover.RET :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.bertrandKummer.{0})

private theorem OAI.NumberTheory.Transcendence.Curves.CurveCoord.bertrandKummer :
    OAI.NumberTheory.Transcendence.Curves.CurveCoord :=
  @OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep

private theorem OAI.NumberTheory.Transcendence.Curves.CurveTopo.bertrandKummer :
    OAI.NumberTheory.Transcendence.Curves.CurveTopo :=
  @OAI.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveCoord.bertrandKummer)

private theorem OAI.NumberTheory.Transcendence.Curves.CurveKillOne.bertrandKummer :
    OAI.NumberTheory.Transcendence.Curves.CurveKillOne :=
  @OAI.NumberTheory.Transcendence.Curves.CurveKillOne.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Cell.HBFinite.bertrandNative)

private theorem OAI.NumberTheory.Transcendence.Curves.Shrinking.bertrandKummer :
    OAI.NumberTheory.Transcendence.Curves.Shrinking :=
  @OAI.NumberTheory.Transcendence.Curves.Shrinking.assemblyStep

private theorem OAI.NumberTheory.Transcendence.Curves.CurveVanish.bertrandKummer :
    OAI.NumberTheory.Transcendence.Curves.CurveVanish :=
  @OAI.NumberTheory.Transcendence.Curves.CurveVanish.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.bertrandKummer)

private theorem OAI.NumberTheory.Transcendence.ArtinCurve.bertrandKummer :
    OAI.NumberTheory.Transcendence.ArtinCurve :=
  @OAI.NumberTheory.Transcendence.ArtinCurve.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.Connectivity.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Curves.CurveKillOne.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Curves.CurveVanish.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.bertrandNative)
    (@OAI.NumberTheory.Transcendence.TopSite.LocalSlice.bertrandNative.{0, 0})

private theorem OAI.NumberTheory.Transcendence.ArtinProper.bertrandKummer.{«u»} :
    OAI.NumberTheory.Transcendence.ArtinProper.{«u»} :=
  @OAI.NumberTheory.Transcendence.ArtinProper.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.ArtinCurve.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.bertrandKummer.{0})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.bertrandKummer.{«u»})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.bertrandKummer.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.bertrandKummer.{(max (0+1) «u»), 0})
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.bertrandKummer.{«u», 0})
    (@OAI.NumberTheory.Transcendence.EtCompareChow.bertrandKummer.{«u», 0})

private theorem OAI.NumberTheory.Transcendence.ArtinComparison.bertrandKummer :
    OAI.NumberTheory.Transcendence.ArtinComparison :=
  @OAI.NumberTheory.Transcendence.ArtinComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.SchFTInduction.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.EtHomotopy.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.EtExcision.bertrandKummer.{0})
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.bertrandNative)
    (@OAI.NumberTheory.Transcendence.BettiExcision.bertrandNative)
    (@OAI.NumberTheory.Transcendence.EtaleAnFacts.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.ArtinProper.bertrandKummer.{0})

theorem OAI.NumberTheory.Transcendence.ArtinKit.bertrandKummer :
    OAI.NumberTheory.Transcendence.ArtinKit :=
  @OAI.NumberTheory.Transcendence.ArtinKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.ArtinComparison.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.ZigComparison.bertrandNative)
    (@OAI.NumberTheory.Transcendence.EtaleAnFacts.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Cell.HBFinite.bertrandNative)

#print axioms OAI.NumberTheory.Transcendence.ArtinKit.bertrandKummer
