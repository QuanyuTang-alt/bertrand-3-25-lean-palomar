module

public import OAI.NumberTheory.Transcendence.Geo.Affine.BertrandKummerFiniteGenerator
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.TopAffine OAI.NumberTheory.Transcendence.IteratedPeriods Cell

variable {E : IntermediateField ℚ ℂ} {ι I n : Type} [Finite ι] [Fintype n] [DecidableEq n]
variable [Resolution] [HBFinite] [KunB] [Frames.Existence]

/-- Extend any frame of the actual finite marked Kummer cell to a subquotient
of a degree-two smooth affine suspension, together with its constant SNC model. -/
theorem existsFiniteKummerCoframe (R : FrameRule E I) (hR : R.Natural)
    (tateFrame : (single (Gm E)).Frames (algebraMap E ℂ) 1 Unit)
    (transfer : SuspensionTransfer) (a : ι → Eˣ)
    (ha : Function.Injective (fun i : Option ι => i.elim 1 a))
    (r : (pair (finiteKummerMarks a)).Frames (algebraMap E ℂ) 1 n)
    {A : Type} [CommRing A] (u : E →+* A) :
    ∃ (S : Suspension ((Gm E).closedImm (finiteKummerMarks a).hom.ker))
      (M : AffineCompactification E) (k : ℕ)
      (w : (single S.space).Frames (algebraMap E ℂ) 2 (Fin k)),
      IsAffine S.space.X ∧ Smooth S.space.π ∧ (∀ x, S.space.π.rdim x = 2) ∧
      M.U = S.space ∧ (M.baseChange u).U = S.space.baseChange (Sp.map u) ∧
      (M.baseChange u).d = 2 ∧ (M.cart u).IsCart ∧
      (R.obj r).Subquotient ((R.obj w).tateTwist (R.obj tateFrame).dual 1) := by
  obtain ⟨S, haff, hsmooth, hdim, M, hM, hbase, hd, hcart⟩ :=
    finiteKummerTopGenerator (algebraMap E ℂ) a ha u
  obtain ⟨k, ⟨w⟩⟩ := (single S.space).exists_frames (algebraMap E ℂ) 2
  have hTate := (hR.reads LandsIn.val tateFrame).dual
  rw [GSys.gsys_Gm, ← GSys.tate] at hTate
  have hSQ := finiteKummerReadoutSubquotient (algebraMap E ℂ) transfer a ha S 0 r.b w.b
    (hR.reads LandsIn.val r) (hR.reads LandsIn.val w) hTate
  exact ⟨S, M, k, w, haff, hsmooth, hdim, hM, hbase, hd, hcart, by simpa using hSQ⟩

end Bertrand325

#print axioms Bertrand325.existsFiniteKummerCoframe
