module
public import Bertrand325.RelationIdealProduct
public import Mathlib.SetTheory.Cardinal.ToNat
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped BigOperators TensorProduct
open MvPolynomial
namespace Bertrand325

abbrev coordinateDimension (k : Type) {A ι : Type} [Field k] [CommRing A] [Algebra k A]
    (v : ι → A) : ℕ := (Algebra.trdeg k (aeval (R := k) v).range).toNat

theorem coordinateDimension_equiv {k A ι κ : Type} [Field k] [CommRing A] [Algebra k A]
    (v : κ → A) (e : ι ≃ κ) : coordinateDimension k (v ∘ e) = coordinateDimension k v := by
  unfold coordinateDimension
  rw [aeval_range, aeval_range, e.surjective.range_comp v]

theorem map_relationIdeal_equiv {k A ι κ : Type} [Field k] [CommRing A] [Algebra k A]
    (v : κ → A) (e : ι ≃ κ) :
    (relationIdeal (R := k) (v ∘ e)).map (rename e).toRingHom = relationIdeal (R := k) v := by
  apply le_antisymm (map_relationIdeal_le v e) ?_
  intro P hP
  have hh : rename (R := k) e.symm P ∈ relationIdeal (R := k) (v ∘ e) := by
    change aeval (R := k) (v ∘ e) (rename e.symm P) = 0
    rw [aeval_rename]
    change aeval (R := k) v P = 0 at hP
    simpa only [Function.comp_def, Equiv.apply_symm_apply] using hP
  have hm := Ideal.mem_map_of_mem (rename (R := k) e).toRingHom hh
  change rename (R := k) e (rename e.symm P) ∈ _ at hm
  simpa only [rename_rename, Equiv.self_comp_symm, rename_id_apply] using hm

theorem coordinate_trdeg_lt_aleph0 {k A ι : Type} [Field k] [CommRing A] [Algebra k A]
    [Finite ι] (v : ι → A) : Algebra.trdeg k (aeval (R := k) v).range < Cardinal.aleph0 := by
  letI : Algebra.FiniteType k (aeval (R := k) v).range :=
    Algebra.FiniteType.of_surjective _ (aeval (R := k) v).rangeRestrict_surjective
  exact trdeg_lt_aleph0_of_finiteType

theorem coordinateDimension_sum_le {k A ι κ : Type} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Finite ι] [Finite κ] (v : ι → A) (w : κ → A) :
    coordinateDimension k (Sum.elim v w) ≤ coordinateDimension k v + coordinateDimension k w := by
  let V := (aeval (R := k) v).range
  let W := (aeval (R := k) w).range
  let f := (aeval (R := k) v).rangeRestrict
  let g := (aeval (R := k) w).rangeRestrict
  letI : Algebra.FiniteType k V := Algebra.FiniteType.of_surjective _
    (aeval (R := k) v).rangeRestrict_surjective
  letI : NoZeroDivisors (V ⊗[k] W) := noZeroDivisors_tensor_of_isAlgClosed
  letI : Nontrivial (V ⊗[k] W) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k V W
      (algebraMap k V).injective (algebraMap k W).injective
  letI : IsDomain (V ⊗[k] W) := NoZeroDivisors.to_isDomain _
  let m := blockTensorMap f g
  let ev := (aeval (R := k) (Sum.elim v w)).rangeRestrict
  have hm : Function.Surjective m := blockTensorMap_surjective f g
    (aeval (R := k) v).rangeRestrict_surjective (aeval (R := k) w).rangeRestrict_surjective
  let h : V ⊗[k] W →ₐ[k] A := Algebra.TensorProduct.lift V.val W.val (fun _ _ => Commute.all _ _)
  have he : h.comp m = aeval (R := k) (Sum.elim v w) := by
    ext i
    cases i with
    | inl i =>
      have hi : (tensorEquivSum k ι κ k).symm (X (Sum.inl i)) = X i ⊗ₜ 1 := by
        apply (tensorEquivSum k ι κ k).injective
        simp
      simp [m, blockTensorMap, f, g, h, hi]
    | inr i =>
      have hi : (tensorEquivSum k ι κ k).symm (X (Sum.inr i)) = 1 ⊗ₜ X i := by
        apply (tensorEquivSum k ι κ k).injective
        simp
      simp [m, blockTensorMap, f, g, h, hi]
  have hk : RingHom.ker m.toRingHom ≤ RingHom.ker ev.toRingHom := by
    intro p hp
    change m p = 0 at hp
    change ev p = 0
    apply Subtype.ext
    change aeval (R := k) (Sum.elim v w) p = 0
    rw [← he, AlgHom.comp_apply, hp, map_zero]
  have hs := trdeg_le_of_surjective (m.liftOfSurjective hm ev hk)
    (m.liftOfSurjective_surjective hm ev hk (aeval (R := k) (Sum.elim v w)).rangeRestrict_surjective)
  rw [trdeg_blockTensor] at hs
  have hv := coordinate_trdeg_lt_aleph0 (k := k) v
  have hw := coordinate_trdeg_lt_aleph0 (k := k) w
  have hfin : Algebra.trdeg k V + Algebra.trdeg k W < Cardinal.aleph0 := by
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp hv
    obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp hw
    change Algebra.trdeg k (aeval (R := k) v).range + Algebra.trdeg k (aeval (R := k) w).range < _
    rw [ha, hb, ← Nat.cast_add]
    exact Cardinal.natCast_lt_aleph0
  simpa only [coordinateDimension, Cardinal.toNat_add hv hw] using Cardinal.toNat_le_toNat hs hfin

theorem relationIdeal_sum_of_coordinateDimension_add {k A ι κ : Type} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Finite ι] [Finite κ] (v : ι → A) (w : κ → A)
    (H : coordinateDimension k (Sum.elim v w) = coordinateDimension k v + coordinateDimension k w) :
    relationIdeal (R := k) (Sum.elim v w) =
      Ideal.map (rename (R := k) Sum.inl).toRingHom (relationIdeal (R := k) v) ⊔
      Ideal.map (rename (R := k) Sum.inr).toRingHom (relationIdeal (R := k) w) := by
  apply relationIdeal_sum_of_trdeg_add v w
  have h := congrArg (fun x : ℕ => (x : Cardinal)) H
  change ((Algebra.trdeg k (aeval (R := k) (Sum.elim v w)).range).toNat : Cardinal) =
    ((coordinateDimension k v + coordinateDimension k w : ℕ) : Cardinal) at h
  unfold coordinateDimension at h
  rw [Nat.cast_add, Cardinal.cast_toNat_of_lt_aleph0 (coordinate_trdeg_lt_aleph0 (k := k) v),
    Cardinal.cast_toNat_of_lt_aleph0 (coordinate_trdeg_lt_aleph0 (k := k) w),
    Cardinal.cast_toNat_of_lt_aleph0 (coordinate_trdeg_lt_aleph0 (k := k) (Sum.elim v w))] at h
  exact h

/-- Separate the first block of a dependent finite family. -/
private def finBlocksSucc {n : ℕ} (σ : Fin (n + 1) → Type) :
    σ 0 ⊕ (Σ i : Fin n, σ i.succ) ≃ (Σ i : Fin (n + 1), σ i) where
  toFun := Sum.elim (Sigma.mk 0) (fun s => ⟨s.1.succ, s.2⟩)
  invFun := fun s => Fin.cases (motive := fun i => σ i → _) Sum.inl
    (fun j x => Sum.inr ⟨j, x⟩) s.1 s.2
  left_inv := by rintro (x | ⟨i,x⟩) <;> simp
  right_inv := by rintro ⟨i,x⟩; induction i using Fin.cases <;> simp

private theorem coordinateDimension_empty {k A ι : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [IsEmpty ι] (v : ι → A) : coordinateDimension k v = 0 := by
  unfold coordinateDimension
  rw [aeval_range, Set.range_eq_empty v, Algebra.adjoin_empty,
    (Algebra.botEquiv k A).trdeg_eq]
  rw [show Algebra.trdeg k k = 0 from trdeg_eq_zero (R := k) (A := k)]
  simp

private theorem relationIdeal_empty {k A ι : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [IsEmpty ι] (v : ι → A) : relationIdeal (R := k) v = ⊥ := by
  apply (RingHom.injective_iff_ker_eq_bot (aeval (R := k) v).toRingHom).mp
  change Function.Injective (aeval (R := k) v)
  rw [← algebraicIndependent_iff_injective_aeval]
  exact algebraicIndependent_empty_type_iff.mpr (algebraMap k A).injective

/-- Dimension is subadditive over any finite sequence of blocks, and equality
forces all relations to come from the individual blocks. -/
theorem finite_relationIdeal_blocks {k A : Type} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] (n : ℕ)
    (σ : Fin n → Type) [∀ i, Finite (σ i)] (v : (Σ i, σ i) → A) :
    coordinateDimension k v ≤ ∑ i, coordinateDimension k (v ∘ Sigma.mk i) ∧
    (coordinateDimension k v = ∑ i, coordinateDimension k (v ∘ Sigma.mk i) →
      relationIdeal (R := k) v = ⨆ i, Ideal.map (rename (R := k) (Sigma.mk i)).toRingHom
        (relationIdeal (R := k) (v ∘ Sigma.mk i))) := by
  induction n with
  | zero => simp [coordinateDimension_empty, relationIdeal_empty]
  | succ n ih =>
    let e := finBlocksSucc σ
    let w := v ∘ Sigma.mk (0 : Fin (n + 1))
    let s : (Σ i : Fin n, σ i.succ) → A := fun p => v ⟨p.1.succ, p.2⟩
    have he : v ∘ e = Sum.elim w s := by funext x; cases x <;> rfl
    have hd := coordinateDimension_equiv (k := k) v e
    rw [he] at hd
    obtain ⟨hle, hrest⟩ := ih (fun i => σ i.succ) s
    have hsplit := coordinateDimension_sum_le (k := k) w s
    rw [hd] at hsplit
    have hs : (∑ i, coordinateDimension k (v ∘ Sigma.mk i)) =
        coordinateDimension k w + ∑ i : Fin n, coordinateDimension k (s ∘ Sigma.mk i) := by
      rw [Fin.sum_univ_succ]
      rfl
    refine ⟨hs ▸ hsplit.trans (Nat.add_le_add_left hle _), ?_⟩
    intro H
    rw [hs] at H
    have htail : coordinateDimension k s = ∑ i : Fin n, coordinateDimension k (s ∘ Sigma.mk i) := by omega
    have hab : coordinateDimension k (Sum.elim w s) = coordinateDimension k w + coordinateDimension k s := by omega
    have hrel := relationIdeal_sum_of_coordinateDimension_add w s hab
    rw [hrest htail] at hrel
    have hm := map_relationIdeal_equiv (k := k) v e
    rw [he, hrel, Ideal.map_sup] at hm
    apply hm.symm.trans
    have map_rename_map {ι₁ ι₂ ι₃ : Type} (f : ι₁ → ι₂) (g : ι₂ → ι₃)
        (I : Ideal (MvPolynomial ι₁ k)) :
        (I.map (rename (R := k) f).toRingHom).map (rename (R := k) g).toRingHom =
          I.map (rename (R := k) (g ∘ f)).toRingHom := by
      rw [Ideal.map_map]
      change I.map ((rename (R := k) g).comp (rename f)).toRingHom = _
      rw [rename_comp_rename]
    simp only [Ideal.map_iSup, map_rename_map]
    let J (i : Fin (n + 1)) := Ideal.map (rename (R := k) (Sigma.mk i)).toRingHom
      (relationIdeal (R := k) (v ∘ Sigma.mk i))
    change J 0 ⊔ (⨆ i : Fin n, J i.succ) = ⨆ i : Fin (n + 1), J i
    apply le_antisymm
    · exact sup_le (le_iSup J 0) (iSup_le fun i => le_iSup J i.succ)
    · apply iSup_le
      intro i
      induction i using Fin.cases with
      | zero => exact le_sup_left
      | succ i => exact (le_iSup (fun j : Fin n => J j.succ) i).trans le_sup_right

end Bertrand325
