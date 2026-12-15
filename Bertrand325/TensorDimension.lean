module
public import Bertrand325.BlockTensor
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped TensorProduct
open MvPolynomial
namespace Bertrand325

/-- The two independent polynomial families remain independent in the tensor product. -/
theorem independent_blockTensor {k A B ι κ : Type} [Field k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {x : ι → A} {y : κ → B} (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent k y) :
    AlgebraicIndependent k (Sum.elim (fun i => x i ⊗ₜ[k] (1 : B))
      (fun i => (1 : A) ⊗ₜ[k] y i)) := by
  let f := MvPolynomial.aeval (R := k) x
  let g := MvPolynomial.aeval (R := k) y
  have he : MvPolynomial.aeval (R := k) (Sum.elim (fun i => x i ⊗ₜ[k] (1 : B))
      (fun i => (1 : A) ⊗ₜ[k] y i)) = blockTensorMap f g := by
    ext i
    cases i with
    | inl i =>
      have h : (tensorEquivSum k ι κ k).symm (X (Sum.inl i)) = X i ⊗ₜ 1 := by
        apply (tensorEquivSum k ι κ k).injective
        simp
      simp [blockTensorMap, f, g, h]
    | inr i =>
      have h : (tensorEquivSum k ι κ k).symm (X (Sum.inr i)) = 1 ⊗ₜ X i := by
        apply (tensorEquivSum k ι κ k).injective
        simp
      simp [blockTensorMap, f, g, h]
  rw [algebraicIndependent_iff_injective_aeval, he]
  exact (TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap hx hy).comp
    (tensorEquivSum k ι κ k).symm.injective

/-- Bases of the two factors combine to a transcendence basis of their tensor
product whenever it is a domain. -/
theorem isTranscendenceBasis_blockTensor {k A B ι κ : Type} [Field k]
    [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
    [Algebra k A] [Algebra k B] [IsDomain (A ⊗[k] B)]
    {x : ι → A} {y : κ → B} (hx : IsTranscendenceBasis k x) (hy : IsTranscendenceBasis k y) :
    IsTranscendenceBasis k (Sum.elim (fun i => x i ⊗ₜ[k] (1 : B))
      (fun i => (1 : A) ⊗ₜ[k] y i)) := by
  let z := Sum.elim (fun i => x i ⊗ₜ[k] (1 : B)) (fun i => (1 : A) ⊗ₜ[k] y i)
  let R := Algebra.adjoin k (Set.range z)
  apply (independent_blockTensor hx.1 hy.1).isTranscendenceBasis_iff_isAlgebraic.mpr
  change Algebra.IsAlgebraic R (A ⊗[k] B)
  let LA : A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft
  let LB : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
  let SA := Algebra.adjoin k (Set.range x)
  let SB := Algebra.adjoin k (Set.range y)
  have hLA : SA.map LA ≤ R := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩
  have hLB : SB.map LB ≤ R := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩
  let fa : SA →ₐ[k] R := (LA.comp SA.val).codRestrict R
    (fun a => hLA ⟨a, a.property, rfl⟩)
  let fb : SB →ₐ[k] R := (LB.comp SB.val).codRestrict R
    (fun b => hLB ⟨b, b.property, rfl⟩)
  have hai : Function.Injective LA :=
    Algebra.TensorProduct.includeLeft_injective (algebraMap k B).injective
  have hbi : Function.Injective LB :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k A).injective
  have ha (a : A) : IsAlgebraic R (LA a) :=
    (hx.isAlgebraic.isAlgebraic a).ringHom_of_comp_eq fa.toRingHom LA.toRingHom
      (fun _ _ h => Subtype.ext (hai (congrArg Subtype.val h))) rfl
  have hb (b : B) : IsAlgebraic R (LB b) :=
    (hy.isAlgebraic.isAlgebraic b).ringHom_of_comp_eq fb.toRingHom LB.toRingHom
      (fun _ _ h => Subtype.ext (hbi (congrArg Subtype.val h))) rfl
  refine ⟨fun t => ?_⟩
  refine TensorProduct.inductionOn t ?_ (fun _ _ ha hb => ha.add hb)
  intro a b
  show IsAlgebraic R (a ⊗ₜ[k] b)
  have h : LA a * LB b = a ⊗ₜ[k] b := by
    change (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) = _
    simp
  exact h ▸ (ha a).mul (hb b)

/-- Transcendence degree is additive for a tensor product which is a domain. -/
theorem trdeg_blockTensor {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k B] [IsDomain (A ⊗[k] B)] :
    Algebra.trdeg k (A ⊗[k] B) = Algebra.trdeg k A + Algebra.trdeg k B := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k A
  obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' k B
  rw [← hx.cardinalMk_eq_trdeg, ← hy.cardinalMk_eq_trdeg]
  simpa only [Cardinal.mk_sum, Cardinal.lift_id] using
    (isTranscendenceBasis_blockTensor hx hy).cardinalMk_eq_trdeg.symm

end Bertrand325