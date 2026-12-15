module

public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometryProof
public import OAI.NumberTheory.Transcendence.Lefschetz.CellProofs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull

@[expose] public section

namespace Bertrand325

open OAI.NumberTheory.Transcendence

/-- The native Betti stiffness laws from analytic moves and geometric
stiffness, using their genuine assembled proofs. -/
theorem nativeStiffGeometry : Betti.StiffGeometry := by
  letI : Betti.StiffTopology := Betti.StiffTopology.assemblyStep
  letI : Betti.AnalyticMoves := Betti.AnalyticMoves.assemblyStep
  exact Betti.StiffGeometry.assemblyStep

/-- Compatibility of the actual cohomology frame with Cartesian base change. -/
theorem nativePeriodBC [Geo.Comparison] : Cell.Frames.PeriodBC :=
  Cell.Frames.PeriodBC.assemblyStep

end Bertrand325
