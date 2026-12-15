module

public import OAI.NumberTheory.Transcendence.Geo.Affine.BertrandKummerFiniteSuspension
public import OAI.NumberTheory.Transcendence.Geo.Affine.BertrandKummerSuspensionDimension
public import OAI.NumberTheory.Transcendence.Geo.Affine.BertrandSuspensionReadout
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BertrandAffineCompactification

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.IteratedPeriods OAI.NumberTheory.Transcendence.TopAffine
open OAI.NumberTheory.Transcendence.Groups Cell

variable {K : Type} [Field K] {ι : Type} [Finite ι]

/-- The joint Kummer cell has an actual smooth affine suspension of relative
dimension two, with the cartesian SNC model used for a constant family. -/
theorem finiteKummerTopGenerator [Resolution] (s : K →+* ℂ) (a : ι → Kˣ)
    (ha : Function.Injective (fun i : Option ι => i.elim 1 a))
    {A : Type} [CommRing A] (u : K →+* A) :
    ∃ S : Suspension ((Gm K).closedImm (finiteKummerMarks a).hom.ker),
      IsAffine S.space.X ∧ Smooth S.space.π ∧ (∀ x, S.space.π.rdim x = 2) ∧
      ∃ M : AffineCompactification K, M.U = S.space ∧
        (M.baseChange u).U = S.space.baseChange (Sp.map u) ∧
        (M.baseChange u).d = 2 ∧ (M.cart u).IsCart := by
  let := s.charZero
  obtain ⟨S, haff, hs, hconn⟩ := finiteKummerSmoothSuspension s a ha
  let : IsAffine S.space.X := haff
  let : Smooth S.space.π := hs
  have hdim := kummerSuspension_rdim s S hconn
  exact ⟨S, haff, hs, hdim, smoothAffine_affineCompactification_baseChange S.space hdim u⟩

/-- The marked relative cohomology is a simultaneous-realization
subquotient of the actual degree-two suspension for any common frame
readout, in particular the one-prime geometric comparison readout. -/
theorem finiteKummerReadoutSubquotient [HBFinite] [KunB]
    {L : IntermediateField ℚ ℂ} {I : Type} (s : K →+* ℂ)
    (transfer : SuspensionTransfer) (a : ι → Kˣ)
    (ha : Function.Injective (fun i : Option ι => i.elim 1 a))
    (S : Suspension ((Gm K).closedImm (finiteKummerMarks a).hom.ker)) (t : ℤ)
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (b : (pair (finiteKummerMarks a)).BBasis s 1 n)
    (c : (single S.space).BBasis s 2 m) {read : RSys.Gen L I → Gauge s}
    {U : RSys L I n} {V : RSys L I m} {τ : RSys L I Unit}
    (hU : RSys.Reads read ((pair (finiteKummerMarks a)).gsys s 1 b) U)
    (hV : RSys.Reads read ((single S.space).gsys s 2 c) V)
    (hτ : RSys.Reads read (GSys.tate s) τ) :
    (U.tateTwist τ t).Subquotient (V.tateTwist τ (t + 1)) := by
  let : IsClosedImmersion (finiteKummerMarks a).hom := finiteKummerMarks_closed a ha
  exact transfer.readout_subquotient s (finiteKummerMarks a) S 1 t
    (finiteKummerMarks_closedImm_range a ha).symm b c hU hV hτ

end Bertrand325

#print axioms Bertrand325.finiteKummerTopGenerator
#print axioms Bertrand325.finiteKummerReadoutSubquotient
