module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
public import OAI.NumberTheory.Transcendence.Deep.Leading.DlogD

@[expose] public noncomputable section

open Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.DiffSpace
open OAI.NumberTheory.Transcendence.Geo

namespace Bertrand325

/-- A closed ordinary form on a smooth projective scheme gives a de Rham
class in the Hodge filtration step indexed by the form degree. -/
theorem projective_closed_form_mem_FD [HodgeComparison]
    {k : Type} [Field k] (σ : k →+* ℂ) (A : SchFT k) [Smooth A.π] [IsProjective A.π]
    (i : ℤ) (x : ((NΓ k).obj (op A)).E i) (hx : ((NΓ k).obj (op A)).Cycle x) :
    A.formsD i (((NΓ k).obj (op A)).cl x) ∈ (Cell.single A).FD i i := by
  let W := (naive (sectionsF i) k).obj (op A)
  let a : W ⟶ₖ (NΓ k).obj (op A) := (naiveMap (incΓF i) k).app (op A)
  let b : W ⟶ₖ (NF k i).obj (op A) := (naiveMap (intoF i) k).app (op A)
  let T := (naiveSpaces k).obj A
  have ha : Function.Surjective (a.f i) :=
    (incΓF_bijective T (p := i) (i := i) le_rfl).surjective
  obtain ⟨y, hy⟩ := ha x
  have hyc : W.Cycle y := by
    change W.d rfl y = 0
    have ha' : Function.Injective (a.f (i + 1)) := incΓF_injective T i (i + 1)
    apply ha'
    rw [map_zero, ← a.comm, hy, hx.d_zero]
  refine (Cell.projective_mem_FD σ i i A _).mpr ⟨b.H i (W.cl y), ?_⟩
  rw [SFT.singleD_formsD]
  have h := congrArg (fun v => (naiveMap v k).app (op A)) (incF_intoF i)
  change ((Ninc k i).app (op A)).comp b = ((Ninto k).app (op A)).comp a at h
  have h' := congrArg (fun f : W ⟶ₖ (N k).obj (op A) =>
    ((dRunit k).app (op A)).H i (f.H i (W.cl y))) h
  simpa only [dRforms, Cx.NatX.comp_app, Cx.Hom.comp_H, AddMonoidHom.comp_apply,
    Cx.Hom.H_cl a hyc, hy] using h'

end Bertrand325

#print axioms Bertrand325.projective_closed_form_mem_FD
