module

public import Bertrand325.JointComparisonAssembly
public import Bertrand325.LevelCoframeConstructor
public import Bertrand325.NativeGeometryInstances
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandNativeHodgeSupport
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandNativeKummerArtin
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandNativeKummerHodge
import Mathlib.RingTheory.Localization.Submodule

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate

/-- The main theorem of the manuscript, under Theorem 7.6(ii) of the
finite-precision comparison paper. -/
theorem bertrand_main (h : OpenAIComparison76iiGeometric) : MainStatement := by
  letI : Resolution := Resolution.bertrandNative
  letI : Geo.Comparison := Geo.Comparison.bertrandNative
  letI : Geo.Mixed := Geo.Mixed.bertrandNative
  letI : Betti.StiffGeometry := nativeStiffGeometry
  letI : Cell.Frames.PeriodBC := nativePeriodBC
  letI : Cell.HBFinite := Cell.HBFinite.bertrandKummer
  letI : Cell.KunB := Cell.KunB.bertrandKummer
  letI : Cell.Frames.Existence := Cell.Frames.Existence.bertrandKummer
  letI : Gm.PeriodDlog := GmPeriodDlog.bertrandKummer
  letI : Example.DlogTheory := Example.DlogTheory.bertrandKummer
  letI : ArchTheory := ArchTheory.bertrandKummer
  letI : ArtinKit := ArtinKit.bertrandKummer
  intro n b r
  exact mainStatement_from_geometry TopAffine.SuspensionTransfer.bertrandKummer h
    (fun E _ m I hI τ => by
      letI : IsNoetherianRing (ellipticLevelHall E I hI τ).A :=
        inferInstanceAs (IsNoetherianRing (EllipticLevelBase E (Fin m)))
      exact levelEllipticCoframeChart_exists (E := E) I hI τ)

/-- Both Bertrand conjectures follow under the same finite-precision
comparison hypothesis. -/
theorem bertrand_corollary (h : OpenAIComparison76iiGeometric) :
    BertrandDerivatives ∧ BertrandValues :=
  bertrand_of_main (bertrand_main h)

end Bertrand325
