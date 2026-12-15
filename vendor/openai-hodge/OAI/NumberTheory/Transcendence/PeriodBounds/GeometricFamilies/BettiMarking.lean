module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Fibers
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.BettiBase
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB

/-! The Betti marking and fiber rewrite from the pinned upstream
`GeometricFamilies.BettiCoordinates` module. -/

@[expose] public noncomputable section

open AlgebraicGeometry Matrix Module
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open MarkedSystems

/-- Betti marking on the universal cover; flatness expressed on paths. -/
structure Marking (H : Hall) (n : Type) (X : Cell (SchFT H.A)) (i : ℤ) where
  b (s : H.Mark) : Basis n ℚ (X.HB (H.seat (H.loc s)) ℚ i)
  flat (a : C(I, H.Mark)) (j : n) :
    ∃ z, ∀ t, X.evB ℚ i ((H.seat.comp H.loc).comp a) t rfl z = b (a t) j

variable {H : Hall} {n : Type} {X : Cell (SchFT H.A)} {i : ℤ}
    (m : Marking H n X i)

namespace Marking

/-- Rewrite a vector from one fiber to an identical fiber. -/
def remark {x y : H.Pt} (e : x = y)
    (v : X.HB (H.seat x) ℚ i) : X.HB (H.seat y) ℚ i :=
  e ▸ v

end Marking
end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
