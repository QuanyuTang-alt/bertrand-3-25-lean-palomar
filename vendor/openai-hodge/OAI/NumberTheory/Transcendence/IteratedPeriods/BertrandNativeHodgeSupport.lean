module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandNativeComparisonSupport
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedAssembly

/-! Native mixed Hodge comparison from upstream GeometricPeriodFields. -/

public section

private theorem OAI.NumberTheory.Transcendence.Geo.HodgeComparison.bertrandNative :
    OAI.NumberTheory.Transcendence.Geo.HodgeComparison :=
  @OAI.NumberTheory.Transcendence.Geo.HodgeComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Analytic.LogPurity.bertrandNative)

theorem OAI.NumberTheory.Transcendence.Geo.Mixed.bertrandNative :
    OAI.NumberTheory.Transcendence.Geo.Mixed :=
  @OAI.NumberTheory.Transcendence.Geo.Mixed.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.HodgeComparison.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Analytic.LogPurity.bertrandNative)

#print axioms OAI.NumberTheory.Transcendence.Geo.Mixed.bertrandNative
