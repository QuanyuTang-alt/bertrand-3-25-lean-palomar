module

public import Bertrand325.KummerMTDimension
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open OAI.NumberTheory.Transcendence.Groups

/-- Actual Zariski dimension of any finite power of a finite-type affine
coordinate space, from regular coordinate splitting rather than a claimed
product dimension. -/
theorem zdim_finite_power {X : Type} [Preaffine X] [ZFiniteType X] [Nonempty X]
    (ι : Type) [Finite ι] :
    zdim (Set.univ : Set (ι → X))=Nat.card ι*zdim (Set.univ : Set X) := by
  have hn (n : ℕ) : zdim (Set.univ : Set (Fin n → X))=n*zdim (Set.univ : Set X) := by
    induction n with
    | zero =>
      have he : ZInducing (fun _ : (Fin 0 → X) ↦ (0:Fin 0 → ℂ)) := by
        apply Regular.zInducing_of_leftInverse (g:=fun _ ↦ fun i ↦ Fin.elim0 i) regular_const regular_const
        intro x
        funext i
        exact Fin.elim0 i
      rw [← he.zdim_range]
      have hr : Set.range (fun _ : (Fin 0 → X) ↦ (0:Fin 0 → ℂ))=Set.univ := by
        apply Set.ext
        intro x
        constructor
        · intro _; trivial
        · intro _
          exact ⟨fun i ↦ Fin.elim0 i,Subsingleton.elim ..⟩
      rw [hr,zdim_univ_pi_complex]
      simp
    | succ n ih =>
      let f : (Fin (n+1) → X) → X × (Fin n → X) := fun x ↦ (x 0,fun i ↦ x i.succ)
      let g : X × (Fin n → X) → (Fin (n+1) → X) := fun x ↦ Fin.cons x.1 x.2
      have hf : Regular f := regular_apply 0 |>.prodMk (regular_pi fun i ↦ regular_apply i.succ)
      have hg : Regular g := by
        apply regular_pi
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact regular_fst
        · exact regular_snd.apply j
      have hl : Function.LeftInverse g f := by
        intro x
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
      have hs : Function.Surjective f := by
        rintro ⟨a,b⟩
        refine ⟨g (a,b),?_⟩
        apply Prod.ext
        · rfl
        · rfl
      rw [(hf.zInducing_of_leftInverse hg hl).zdim_eq (by rw [hs.range_eq,zClosure_univ]),
        zdim_univ_prod,ih]
      simp only [Nat.succ_mul,Nat.add_comm]
  letI := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hf : Regular (fun x : ι → X ↦ fun i : Fin (Fintype.card ι) ↦ x (e.symm i)) :=
    regular_pi fun i ↦ regular_apply (e.symm i)
  have hg : Regular (fun x : Fin (Fintype.card ι) → X ↦ fun i ↦ x (e i)) :=
    regular_pi fun i ↦ regular_apply (e i)
  have hl : Function.LeftInverse (fun x : Fin (Fintype.card ι) → X ↦ fun i ↦ x (e i))
      (fun x : ι → X ↦ fun i : Fin (Fintype.card ι) ↦ x (e.symm i)) := by
    intro x
    funext i
    simp
  have hs : Function.Surjective (fun x : ι → X ↦ fun i : Fin (Fintype.card ι) ↦ x (e.symm i)) := by
    intro x
    refine ⟨fun i ↦ x (e i),?_⟩
    funext i
    simp
  rw [(hf.zInducing_of_leftInverse hg hl).zdim_eq (by rw [hs.range_eq,zClosure_univ]),hn,
    Nat.card_eq_fintype_card]

end Bertrand325
