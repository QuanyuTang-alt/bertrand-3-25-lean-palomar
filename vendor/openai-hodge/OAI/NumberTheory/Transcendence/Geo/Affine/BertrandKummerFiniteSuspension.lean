module

public import OAI.NumberTheory.Transcendence.Geo.Affine.BertrandKummerSuspension
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Set SFT
open OAI.NumberTheory.Transcendence.TopAffine
open OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer

variable {K : Type} [Field K] {ι : Type} [Finite ι]

/-- Mark the multiplicative group at 1 and at all entries of the family. -/
abbrev finiteKummerMarks (a : ι → Kˣ) : markObj (Sp K) (Option ι) ⟶ Gm K :=
  markMap (fun i : Option ι => Gm.sectionOf (i.elim 1 a))

/-- Distinct marks define the actual closed immersion into the punctured line. -/
theorem finiteKummerMarks_closed (a : ι → Kˣ)
    (ha : Function.Injective (fun i : Option ι => i.elim 1 a)) :
    IsClosedImmersion (finiteKummerMarks a).hom := by
  apply Global.closed_markMap
  intro F _ s i j h
  apply ha
  apply Units.ext
  apply (show Function.Injective s.toRingHom.toMonoidHom from s.toRingHom.injective)
  simpa only [Gm.ptEquiv_sectionOf_pt, Units.coe_map] using
    congrArg (fun z => (Gm.ptEquiv s z).val) h

private theorem finiteKummerSpots_smooth : Smooth (markObj (Sp K) (Option ι)).π := by
  let : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  apply SFT.mark_source
  intro i
  rw [(SFT.markIn (Sp K) i).over]
  change Smooth (𝟙 (Sp K))
  infer_instance

/-- The known comparison of the support of the center applies also to
the joint cell carrying all logarithms at once. -/
theorem finiteKummerMarks_closedImm_range (a : ι → Kˣ)
    (ha : Function.Injective (fun i : Option ι => i.elim 1 a)) :
    range ((Gm K).closedImm (finiteKummerMarks a).hom.ker).hom =
      range (finiteKummerMarks a).hom := by
  let : IsClosedImmersion (finiteKummerMarks a).hom := finiteKummerMarks_closed a ha
  rw [SFT.closedImm_hom, Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker,
    (finiteKummerMarks a).hom.isClosedEmbedding.isClosed_range.closure_eq]

/-- One smooth affine suspension realizes the joint path cell of a finite
family of distinct marks, including its single shared Tate line. -/
theorem finiteKummerSmoothSuspension (s : K →+* ℂ) (a : ι → Kˣ)
    (ha : Function.Injective (fun i : Option ι => i.elim 1 a)) :
    ∃ S : Suspension ((Gm K).closedImm (finiteKummerMarks a).hom.ker),
      IsAffine S.space.X ∧ Smooth S.space.π ∧ PathConnectedSpace (S.space.pt (Sp.pt s)) := by
  let := s.charZero
  let : IsClosedImmersion (finiteKummerMarks a).hom := finiteKummerMarks_closed a ha
  let : Smooth (markObj (Sp K) (Option ι)).π := finiteKummerSpots_smooth
  let e := (Gm.anHomeomorph (Sp.pt s)).symm
  let : PathConnectedSpace ((Gm K).pt (Sp.pt s)) := e.surjective.pathConnectedSpace e.continuous
  exact suspension_of_smooth s (finiteKummerMarks a)

end Bertrand325

#print axioms Bertrand325.finiteKummerMarks_closedImm_range
#print axioms Bertrand325.finiteKummerSmoothSuspension
