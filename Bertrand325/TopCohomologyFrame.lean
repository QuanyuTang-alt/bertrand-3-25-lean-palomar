module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiMarking
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tate
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace Bertrand325

open Matrix AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds MarkedSystems GeometricFamilies

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]

/-- The comparison and Hodge structure in specified geometric frames.
The comparison here takes the marked Betti space to the de Rham space. -/
structure CohomologyFrameData (H : Hall) (n : Type) [Fintype n] [DecidableEq n] where
  comparison : H.Mark → GL n ℂ
  fiber : H.Mark → MHS n

namespace CohomologyFrameData

def tate (H : Hall) (j : ℤ) : CohomologyFrameData H Unit where
  comparison _ := GeneralLinearGroup.scalar Unit (tatePeriodUnit ^ j)
  fiber _ := MHS.step Unit (-j)

def sum {m : Type} [Fintype m] [DecidableEq m]
    (A : CohomologyFrameData H n) (B : CohomologyFrameData H m) : CohomologyFrameData H (n ⊕ m) where
  comparison s := glSum (A.comparison s, B.comparison s)
  fiber s := (A.fiber s).sum (B.fiber s)

def twist (A : CohomologyFrameData H n) (j : ℤ) : CohomologyFrameData H (n × Unit) where
  comparison s := glTens (A.comparison s, (tate H j).comparison s)
  fiber s := (A.fiber s).tens ((tate H j).fiber s)

end CohomologyFrameData

/-- A genuinely geometric top-cohomology generator for the unit anchor.
Only the changing Betti and de Rham readouts enter the complex graph.
The arithmetic realization of this generator is that of the same
algebraic family with unit coefficients. -/
structure TopCohomologyFrame (H : Hall) (n : Type) [Fintype n] [DecidableEq n] where
  compactification : SNC H.A
  degree : ℕ
  affine : IsAffineHom compactification.U.π
  dim : ∀ z, compactification.U.π.rdim z = degree
  marking : Marking H n (Cell.single compactification.U) degree
  deRham : Basis n H.A ((Cell.single compactification.U).HN degree)
  data : CohomologyFrameData H n
  periods (s : H.Mark) :
    FitsPeriod (H.seat (H.loc s)) (marking.b s) deRham (data.comparison s)⁻¹
  hodge (s : H.Mark) :
    FitsMHS (H.seat (H.loc s)) (marking.b s) (data.fiber s)
  integral (s : H.Mark) :
    (Cell.single compactification.U).IntegralBasis _ degree (marking.b s)
  level (s t : H.Mark) (e : H.loc s = H.loc t) :
    ∃ G : GL n ℤ,
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) G = 1 ∧
      ∀ j, Marking.remark e (marking.b s j) =
        ∑ k, (G.val k j : ℚ) • marking.b t k

end Bertrand325
