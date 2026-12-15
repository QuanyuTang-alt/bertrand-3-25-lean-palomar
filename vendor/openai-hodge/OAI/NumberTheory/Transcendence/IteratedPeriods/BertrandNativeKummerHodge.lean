module

public import OAI.NumberTheory.Transcendence.Deep.Leading.LogGammaProof
public import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandNativeHodgeSupport
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandNativeKummerBase
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.DlogProof
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheoryProof
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ForgetToQ
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMixed
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodCross

/-!
# Native Kummer Hodge comparison support

The relevant proof assemblies in the pinned upstream sources.
-/

public section

private theorem OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed.bertrandKummer :
    OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed :=
  @OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.Mixed.bertrandNative)

private theorem OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural.bertrandKummer :
    OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural :=
  @OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.bertrandNative)

private theorem OAI.NumberTheory.Transcendence.Spread.BasicFacts.bertrandKummer.{«u»} :
    OAI.NumberTheory.Transcendence.Spread.BasicFacts.{«u»} :=
  @OAI.NumberTheory.Transcendence.Spread.BasicFacts.assemblyStep.{«u»}

private theorem OAI.NumberTheory.Transcendence.Cell.ForgetToQ.bertrandKummer :
    OAI.NumberTheory.Transcendence.Cell.ForgetToQ :=
  @OAI.NumberTheory.Transcendence.Cell.ForgetToQ.assemblyStep
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.bertrandKummer.{0})

theorem OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.bertrandKummer :
    OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory :=
  @OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Cell.ForgetToQ.bertrandKummer)

private theorem OAI.NumberTheory.Transcendence.Geo.LogGammaInj.bertrandKummer :
    OAI.NumberTheory.Transcendence.Geo.LogGammaInj :=
  @OAI.NumberTheory.Transcendence.Geo.LogGammaInj.assemblyStep
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.bertrandNative)

theorem OAI.NumberTheory.Transcendence.MumfordTate.Example.DlogTheory.bertrandKummer :
    OAI.NumberTheory.Transcendence.MumfordTate.Example.DlogTheory :=
  @OAI.NumberTheory.Transcendence.MumfordTate.Example.DlogTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Geo.LogComparison.bertrandNative)
    (@OAI.NumberTheory.Transcendence.Geo.LogGammaInj.bertrandKummer)

#print axioms OAI.NumberTheory.Transcendence.MumfordTate.Example.DlogTheory.bertrandKummer
#print axioms OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.bertrandKummer
