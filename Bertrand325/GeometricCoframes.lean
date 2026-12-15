module

public import Bertrand325.TopCohomologyFrame
public import Bertrand325.BettiDeRhamEtale
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs

@[expose] public noncomputable section

namespace Bertrand325

open Matrix AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate
open PeriodBounds MarkedSystems GeometricFamilies

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]

/-- The prime for the dyadic realization in the comparison theorem. -/
def comparisonDyadicPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- A fixed-field subquotient of top cohomology, compared in the Betti,
algebraic de Rham and étale realizations. Its pullback to the base uses
the constant Betti marking. -/
def ConstantCohomologyFrame (p : Nat.Primes) (D : CohomologyFrameData H n) : Prop :=
  ∃ (Z : SNC H.E) (r : ℕ) (m : Type) (_ : DecidableEq m) (_ : Fintype m)
    (F : (Cell.single Z.U).Frames (algebraMap H.E ℂ) r m)
    (T : (Cell.single (Gm H.E)).Frames (algebraMap H.E ℂ) 1 Unit)
    (j : ℤ) (X : RSys H.E (HT ⊕ GK H.E) n),
    IsAffineHom Z.U.π ∧ (∀ z, Z.U.π.rdim z = r) ∧
    X.Subquotient (((bettiDeRhamEtale H.E p).obj F).tateTwist
      ((bettiDeRhamEtale H.E p).obj T).dual j) ∧
    (∀ s, D.comparison s = X.P) ∧
    ∀ s t, (D.fiber s).action t = X.T (.inl t)

/-- Geometric presentations by top-degree generators, fixed-field
subquotients, and Tate twists. The changing markings are at level four. -/
inductive UnitGeometricCoframe (p : Nat.Primes) (H : Hall) :
    {n : Type} → [Fintype n] → [DecidableEq n] → CohomologyFrameData H n → Prop where
  | top {n : Type} [Fintype n] [DecidableEq n] (F : TopCohomologyFrame H n) :
      UnitGeometricCoframe p H F.data
  | constant {n : Type} [Fintype n] [DecidableEq n] {D : CohomologyFrameData H n} :
      ConstantCohomologyFrame p D → UnitGeometricCoframe p H D
  | tate (j : ℤ) : UnitGeometricCoframe p H (CohomologyFrameData.tate H j)
  | twist {n : Type} [Fintype n] [DecidableEq n] (F : TopCohomologyFrame H n) (j : ℤ) :
      UnitGeometricCoframe p H (F.data.twist j)
  | sum {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
      {D : CohomologyFrameData H n} {E : CohomologyFrameData H m} :
      UnitGeometricCoframe p H D → UnitGeometricCoframe p H E →
        UnitGeometricCoframe p H (D.sum E)

end Bertrand325
