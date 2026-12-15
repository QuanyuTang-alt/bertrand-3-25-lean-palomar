module

public import OAI.NumberTheory.Transcendence.Curves.Dlog
public import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionSpanProof
public import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionTransfer
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunBProof
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandNativeComparisonSupport
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull

/-!
# Native Kummer suspension and cohomology support

The relevant proof assemblies in the pinned upstream sources.
-/

public section

theorem OAI.NumberTheory.Transcendence.GmPeriodDlog.bertrandKummer :
    OAI.NumberTheory.Transcendence.GmPeriodDlog :=
  @OAI.NumberTheory.Transcendence.GmPeriodDlog.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.bertrandNative)

private theorem OAI.NumberTheory.Transcendence.TopAffine.SuspensionSpan.bertrandKummer :
    OAI.NumberTheory.Transcendence.TopAffine.SuspensionSpan :=
  @OAI.NumberTheory.Transcendence.TopAffine.SuspensionSpan.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.SATopology.bertrandNative)
    (@OAI.NumberTheory.Transcendence.BettiExcision.bertrandNative)

theorem OAI.NumberTheory.Transcendence.TopAffine.SuspensionTransfer.bertrandKummer :
    OAI.NumberTheory.Transcendence.TopAffine.SuspensionTransfer :=
  @OAI.NumberTheory.Transcendence.TopAffine.SuspensionTransfer.assemblyStep
    (@OAI.NumberTheory.Transcendence.TopAffine.SuspensionSpan.bertrandKummer)

theorem OAI.NumberTheory.Transcendence.Cell.KunB.bertrandKummer :
    OAI.NumberTheory.Transcendence.Cell.KunB :=
  @OAI.NumberTheory.Transcendence.Cell.KunB.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.bertrandNative)

private theorem OAI.NumberTheory.Transcendence.Cell.Frames.PeriodBC.bertrandKummer :
    OAI.NumberTheory.Transcendence.Cell.Frames.PeriodBC :=
  @OAI.NumberTheory.Transcendence.Cell.Frames.PeriodBC.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.bertrandNative)

theorem OAI.NumberTheory.Transcendence.Cell.HBFinite.bertrandKummer :
    OAI.NumberTheory.Transcendence.Cell.HBFinite := OAI.NumberTheory.Transcendence.Cell.HBFinite.bertrandNative

theorem OAI.NumberTheory.Transcendence.Cell.Frames.Existence.bertrandKummer :
    OAI.NumberTheory.Transcendence.Cell.Frames.Existence :=
  @OAI.NumberTheory.Transcendence.Cell.Frames.Existence.assemblyStep
    (@OAI.NumberTheory.Transcendence.Cell.Frames.PeriodBC.bertrandKummer)
    (@OAI.NumberTheory.Transcendence.Cell.HBFinite.bertrandNative)
