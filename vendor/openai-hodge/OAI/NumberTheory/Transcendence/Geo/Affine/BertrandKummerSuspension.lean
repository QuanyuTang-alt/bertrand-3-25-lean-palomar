module

public import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionModel
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer.Global.MarkedPairs
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence.TopAffine
open OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer

variable {K : Type} [Field K]

/-- The scheme of the two distinct marks is smooth over the coefficient field. -/
theorem globalKummerSpots_smooth : Smooth (Global.spots (Sp K)).π := by
  let : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  apply SFT.mark_source
  intro i
  rw [(SFT.markIn (Sp K) i).over]
  change Smooth (𝟙 (Sp K))
  exact inferInstanceAs (Smooth (𝟙 (Sp K)))

/-- The canonical closed subscheme of the marking has the same support as the
actual marked map, which is the equality used for suspension transfer. -/
theorem globalKummerMarks_closedImm_range (a : Kˣ) (ha : IsUnit ((a : K) - 1)) :
    range ((Gm K).closedImm (Global.marks a).hom.ker).hom = range (Global.marks a).hom := by
  letI := Global.closed_marks a ha
  rw [SFT.closedImm_hom, Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker,
    (Global.marks a).hom.isClosedEmbedding.isClosed_range.closure_eq]

/-- The actual relative Kummer pair has a smooth affine suspension over its
coefficient field, with path connected complex points. -/
theorem globalKummerSmoothSuspension (s : K →+* ℂ) (a : Kˣ)
    (ha : IsUnit ((a : K) - 1)) :
    ∃ S : Suspension ((Gm K).closedImm (Global.marks a).hom.ker),
      IsAffine S.space.X ∧ Smooth S.space.π ∧ PathConnectedSpace (S.space.pt (Sp.pt s)) := by
  letI := s.charZero
  letI := Global.closed_marks a ha
  letI : Smooth (Global.spots (Sp K)).π := globalKummerSpots_smooth
  let e := (Gm.anHomeomorph (Sp.pt s)).symm
  letI : PathConnectedSpace ((Gm K).pt (Sp.pt s)) := e.surjective.pathConnectedSpace e.continuous
  exact suspension_of_smooth s (Global.marks a)

end Bertrand325

#print axioms Bertrand325.globalKummerSpots_smooth
#print axioms Bertrand325.globalKummerMarks_closedImm_range
#print axioms Bertrand325.globalKummerSmoothSuspension
