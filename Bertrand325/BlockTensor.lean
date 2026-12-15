module
public import Bertrand325.TensorSeparation
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped TensorProduct
namespace Bertrand325
open MvPolynomial

/-- The polynomial map to the tensor product of two actual coordinate algebras. -/
def blockTensorMap {k A B ι κ : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : MvPolynomial ι k →ₐ[k] A)
    (g : MvPolynomial κ k →ₐ[k] B) : MvPolynomial (ι ⊕ κ) k →ₐ[k] A ⊗[k] B :=
  (Algebra.TensorProduct.map f g).comp (tensorEquivSum k ι κ k).symm.toAlgHom

/-- Two block ideals extend to precisely the kernel of the coordinate-algebra
product map, not merely a subset of it. -/
theorem ker_blockTensorMap {k A B ι κ : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : MvPolynomial ι k →ₐ[k] A)
    (g : MvPolynomial κ k →ₐ[k] B) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    RingHom.ker (blockTensorMap f g).toRingHom =
      Ideal.map (rename (R := k) Sum.inl).toRingHom (RingHom.ker f.toRingHom) ⊔
      Ideal.map (rename (R := k) Sum.inr).toRingHom (RingHom.ker g.toRingHom) := by
  let e := tensorEquivSum k ι κ k
  have hl : e.toAlgHom.comp Algebra.TensorProduct.includeLeft = rename (R := k) Sum.inl := by
    ext i
    simp [e]
  have hr : e.toAlgHom.comp Algebra.TensorProduct.includeRight = rename (R := k) Sum.inr := by
    ext i
    simp [e]
  have hm : RingHom.ker (blockTensorMap f g).toRingHom =
      Ideal.map e.toRingEquiv.toRingHom (RingHom.ker (Algebra.TensorProduct.map f g).toRingHom) := by
    change RingHom.ker ((Algebra.TensorProduct.map f g).toRingHom.comp e.symm.toRingEquiv.toRingHom) = _
    rw [← RingHom.comap_ker]
    exact (Ideal.map_comap_of_equiv e.toRingEquiv).symm
  have hk : RingHom.ker (Algebra.TensorProduct.map f g).toRingHom =
      (RingHom.ker f.toRingHom).map Algebra.TensorProduct.includeLeft.toRingHom ⊔
        (RingHom.ker g.toRingHom).map Algebra.TensorProduct.includeRight.toRingHom :=
    Algebra.TensorProduct.map_ker f g hf hg
  rw [hm, hk, Ideal.map_sup, Ideal.map_map, Ideal.map_map]
  change Ideal.map (e.toAlgHom.comp Algebra.TensorProduct.includeLeft).toRingHom _ ⊔
      Ideal.map (e.toAlgHom.comp Algebra.TensorProduct.includeRight).toRingHom _ = _
  rw [hl, hr]

/-- Surjectivity of the product map on genuine coordinate algebras. -/
theorem blockTensorMap_surjective {k A B ι κ : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : MvPolynomial ι k →ₐ[k] A)
    (g : MvPolynomial κ k →ₐ[k] B) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (blockTensorMap f g) :=
  (Algebra.TensorProduct.map_surjective f g hf hg).comp (tensorEquivSum k ι κ k).symm.surjective

/-- The sum of two genuine block relation ideals is prime over an algebraically
closed field. This uses the proved tensor-domain property, not an extra
geometric irreducibility hypothesis. -/
theorem isPrime_sum_block_kernels {k A B ι κ : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra k A] [Algebra k B] [Finite ι]
    (f : MvPolynomial ι k →ₐ[k] A) (g : MvPolynomial κ k →ₐ[k] B)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (Ideal.map (rename (R := k) Sum.inl).toRingHom (RingHom.ker f.toRingHom) ⊔
      Ideal.map (rename (R := k) Sum.inr).toRingHom (RingHom.ker g.toRingHom)).IsPrime := by
  letI : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective f hf
  letI : NoZeroDivisors (A ⊗[k] B) := noZeroDivisors_tensor_of_isAlgClosed
  letI : Nontrivial (A ⊗[k] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k A B
      (algebraMap k A).injective (algebraMap k B).injective
  letI : IsDomain (A ⊗[k] B) := NoZeroDivisors.to_isDomain _
  rw [← ker_blockTensorMap f g hf hg]
  exact RingHom.ker_isPrime _

end Bertrand325
