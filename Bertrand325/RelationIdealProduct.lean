module

public import Bertrand325.TensorDimension
public import Bertrand325.EqualDimension
public import Bertrand325.RelationIdeal

@[expose] public noncomputable section

namespace Bertrand325
open MvPolynomial
open scoped TensorProduct

/-- The two-block relation ideal identity once the product and the actual locus
have the same transcendence degree. The primeness of the product ideal is proved. -/
theorem relationIdeal_sum_of_trdeg_eq {k A ι κ : Type} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Finite ι] [Finite κ]
    (v : ι → A) (w : κ → A)
    (hdim : Algebra.trdeg k
      ((MvPolynomial.aeval (R := k) v).range ⊗[k] (MvPolynomial.aeval (R := k) w).range) =
      Algebra.trdeg k (MvPolynomial.aeval (R := k) (Sum.elim v w)).range) :
    relationIdeal (R := k) (Sum.elim v w) =
      Ideal.map (rename (R := k) Sum.inl).toRingHom (relationIdeal (R := k) v) ⊔
      Ideal.map (rename (R := k) Sum.inr).toRingHom (relationIdeal (R := k) w) := by
  let f := (MvPolynomial.aeval (R := k) v).rangeRestrict
  let g := (MvPolynomial.aeval (R := k) w).rangeRestrict
  have hf := (MvPolynomial.aeval (R := k) v).rangeRestrict_surjective
  have hg := (MvPolynomial.aeval (R := k) w).rangeRestrict_surjective
  let I := RingHom.ker (blockTensorMap f g).toRingHom
  have hI : I = Ideal.map (rename (R := k) Sum.inl).toRingHom (relationIdeal (R := k) v) ⊔
      Ideal.map (rename (R := k) Sum.inr).toRingHom (relationIdeal (R := k) w) := by
    rw [show I = RingHom.ker (blockTensorMap f g).toRingHom from rfl,
      ker_blockTensorMap f g hf hg]
    have hk {χ : Type} (x : χ → A) :
        RingHom.ker (aeval (R := k) x).rangeRestrict.toRingHom = relationIdeal (R := k) x := by
      ext p
      change (aeval (R := k) x).rangeRestrict p = 0 ↔ aeval (R := k) x p = 0
      constructor
      · intro h
        exact congrArg Subtype.val h
      · intro h
        apply Subtype.ext
        exact h
    rw [show RingHom.ker f.toRingHom = relationIdeal (R := k) v from hk v,
      show RingHom.ker g.toRingHom = relationIdeal (R := k) w from hk w]
  have hpr : I.IsPrime := by
    unfold I
    rw [ker_blockTensorMap f g hf hg]
    exact isPrime_sum_block_kernels f g hf hg
  letI : I.IsPrime := hpr
  have hle : I ≤ relationIdeal (R := k) (Sum.elim v w) := by
    rw [hI]
    exact sup_le (map_relationIdeal_le (Sum.elim v w) Sum.inl)
      (map_relationIdeal_le (Sum.elim v w) Sum.inr)
  have htr := (Ideal.quotientKerAlgEquivOfSurjective (blockTensorMap_surjective f g hf hg)).trdeg_eq
  exact (relationIdeal_eq_of_prime_of_trdeg_eq (Sum.elim v w) I hle (htr.trans hdim)).trans hI

/-- Additivity of the actual coordinate dimension suffices for the two-block
identity. The dimension of the tensor product is a theorem, not a premise. -/
theorem relationIdeal_sum_of_trdeg_add {k A ι κ : Type} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Finite ι] [Finite κ]
    (v : ι → A) (w : κ → A)
    (hdim : Algebra.trdeg k (aeval (R := k) (Sum.elim v w)).range =
      Algebra.trdeg k (aeval (R := k) v).range + Algebra.trdeg k (aeval (R := k) w).range) :
    relationIdeal (R := k) (Sum.elim v w) =
      Ideal.map (rename (R := k) Sum.inl).toRingHom (relationIdeal (R := k) v) ⊔
      Ideal.map (rename (R := k) Sum.inr).toRingHom (relationIdeal (R := k) w) := by
  let V := (aeval (R := k) v).range
  let W := (aeval (R := k) w).range
  letI : Algebra.FiniteType k V :=
    Algebra.FiniteType.of_surjective _ (aeval (R := k) v).rangeRestrict_surjective
  letI : NoZeroDivisors (V ⊗[k] W) := noZeroDivisors_tensor_of_isAlgClosed
  letI : Nontrivial (V ⊗[k] W) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k V W
      (algebraMap k V).injective (algebraMap k W).injective
  letI : IsDomain (V ⊗[k] W) := NoZeroDivisors.to_isDomain _
  apply relationIdeal_sum_of_trdeg_eq v w
  exact trdeg_blockTensor.trans hdim.symm

end Bertrand325
