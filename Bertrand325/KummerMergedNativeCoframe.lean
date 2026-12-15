module

public import Bertrand325.KummerDistinctEndpoints
public import Bertrand325.KummerFiniteCoframe
public import Bertrand325.KummerNativeMatrixEntries
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Frames

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.TopAffine OAI.NumberTheory.Transcendence.IteratedPeriods Cell

variable {E : IntermediateField ℚ ℂ} {ι I : Type} [Fintype ι] [DecidableEq ι]
variable [Resolution] [KunB] [Frames.Existence] [Example.DlogTheory]

/-- A joint Kummer coframe from one finite-mark relative cell, together with
its actual top-degree constant affine family. The two displayed systems use
the same frames: the explicit Hodge comparison is the dual of `r.hsys`, and
the simultaneous arithmetic subquotient is stated directly on `R.obj r`. -/
theorem existsNativeMergedKummerCoframe (R : FrameRule E I) (hR : R.Natural)
    (tateFrame : (single (Gm E)).Frames (algebraMap E ℂ) 1 Unit)
    (transfer : SuspensionTransfer) (a : ι → Eˣ) (L : ι → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L))
    (hExp : ∀ i, Complex.exp (L i) = algebraMap E ℂ (a i))
    {A : Type} [CommRing A] (u : E →+* A) :
    ∃ (S : Suspension ((Gm E).closedImm (finiteKummerMarks a).hom.ker))
      (M : AffineCompactification E) (k : ℕ)
      (r : (pair (finiteKummerMarks a)).Frames (algebraMap E ℂ) 1 (Option ι))
      (w : (single S.space).Frames (algebraMap E ℂ) 2 (Fin k)),
      IsAffine S.space.X ∧ Smooth S.space.π ∧ (∀ x, S.space.π.rdim x = 2) ∧
      M.U = S.space ∧ (M.baseChange u).U = S.space.baseChange (Sp.map u) ∧
      (M.baseChange u).d = 2 ∧ (M.cart u).IsCart ∧
      r.hsys.dual.P = kummerAffine (Units.mk0 theta theta_ne_zero) L ∧
      (∀ t : HT, r.hsys.dual.T t = (kummerComputedMHS L).action t) ∧
      (R.obj r).Subquotient ((R.obj w).tateTwist (R.obj tateFrame).dual 1) := by
  have ha := finiteKummerEndpoints_injective (algebraMap E ℂ) a L hL hExp
  let logs : Example.Choice (algebraMap E ℂ) a := ⟨L, hExp⟩
  obtain ⟨r, _, hr⟩ := logs.exists_frames
  change (pair (finiteKummerMarks a)).Frames (algebraMap E ℂ) 1 (Option ι) at r
  have hr' : r.hsys.dual = Example.system L := hr
  have hP := congrArg (fun X : HSys (Option ι) => X.P) hr'
  have hT (t : HT) := congrArg (fun X : HSys (Option ι) => X.T t) hr'
  obtain ⟨S, M, k, w, haff, hsmooth, hdim, hM, hbase, hd, hcart, hSQ⟩ :=
    existsFiniteKummerCoframe R hR tateFrame transfer a ha r u
  exact ⟨S, M, k, r, w, haff, hsmooth, hdim, hM, hbase, hd, hcart,
    hP.trans (kummerNativeSystem_P L), fun t => (hT t).trans (kummerNativeSystem_T L t), hSQ⟩

end Bertrand325

#print axioms Bertrand325.existsNativeMergedKummerCoframe
