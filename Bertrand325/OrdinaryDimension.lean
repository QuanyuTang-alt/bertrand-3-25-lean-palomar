module

public import Bertrand325.ComparisonLocus
public import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public noncomputable section

open scoped TensorProduct
open MvPolynomial
open OAI.NumberTheory.Transcendence.Groups

namespace Bertrand325

section ScalarExtension

variable {k A E : Type} [Field k] [Field E] [CommRing A]
  [IsDomain A] [Algebra k A] [Algebra k E] [IsDomain (E ⊗[k] A)]

/-- A transcendence basis remains a basis after scalar extension. -/
theorem isTranscendenceBasis_scalarExtension {ι : Type} {a : ι → A}
    (ha : IsTranscendenceBasis k a) :
    IsTranscendenceBasis E (fun i => (1 : E) ⊗ₜ[k] a i) := by
  let P := MvPolynomial ι k
  let f : P →ₐ[k] A := aeval a
  let B := E ⊗[k] A
  let g : E ⊗[k] P →ₐ[E] B := Algebra.TensorProduct.map (AlgHom.id E E) f
  let e : E ⊗[k] P ≃ₐ[E] MvPolynomial ι E := MvPolynomial.algebraTensorAlgEquiv k E
  have hg : Function.Injective g := by
    change Function.Injective (TensorProduct.map (LinearMap.id : E →ₗ[k] E) f.toLinearMap)
    exact TensorProduct.map_injective_of_flat_flat _ _ (fun _ _ h => h) ha.1
  have hge : (aeval (R := E) (fun i => (1 : E) ⊗ₜ[k] a i)) = g.comp e.symm.toAlgHom := by
    ext i
    rw [MvPolynomial.aeval_X, AlgHom.comp_apply]
    change (1 : E) ⊗ₜ[k] a i = g (e.symm (X i))
    have hx : e.symm (X i) = (1 : E) ⊗ₜ[k] X i :=
      MvPolynomial.algebraTensorAlgEquiv_symm_X k E i
    rw [hx]
    change (1 : E) ⊗ₜ[k] a i =
      TensorProduct.map (LinearMap.id : E →ₗ[k] E) f.toLinearMap ((1 : E) ⊗ₜ[k] X i)
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change (1 : E) ⊗ₜ[k] a i = (1 : E) ⊗ₜ[k] f (X i)
    rw [show f (X i) = a i from MvPolynomial.aeval_X _ _]
  have hi : AlgebraicIndependent E (fun i => (1 : E) ⊗ₜ[k] a i) := by
    rw [algebraicIndependent_iff_injective_aeval, hge]
    exact hg.comp e.symm.injective
  apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
  let R : Subalgebra E B := Algebra.adjoin E (Set.range fun i => (1 : E) ⊗ₜ[k] a i)
  change Algebra.IsAlgebraic R B
  let LA : A →ₐ[k] B := Algebra.TensorProduct.includeRight
  let S := Algebra.adjoin k (Set.range a)
  have hs : S.map LA ≤ R.restrictScalars k := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  let fs : S →ₐ[k] R.restrictScalars k := (LA.comp S.val).codRestrict _ (fun b =>
    hs ⟨b, b.property, rfl⟩)
  have hLA : Function.Injective LA :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k E).injective
  have hA (a : A) : IsAlgebraic R (LA a) :=
    (ha.isAlgebraic.isAlgebraic a).ringHom_of_comp_eq fs.toRingHom LA.toRingHom
      (fun _ _ h => Subtype.ext (hLA (congrArg Subtype.val h))) rfl
  have hE (b : E) : IsAlgebraic R (b ⊗ₜ[k] (1 : A)) :=
    isAlgebraic_algebraMap (⟨algebraMap E B b, R.algebraMap_mem b⟩ : R)
  refine ⟨fun z => TensorProduct.inductionOn z ?_ (fun _ _ hb hc => hb.add hc)⟩
  intro b a
  have hmul : (b ⊗ₜ[k] (1 : A)) * LA a = b ⊗ₜ[k] a := by
    change (b ⊗ₜ[k] (1 : A)) * ((1 : E) ⊗ₜ[k] a) = b ⊗ₜ[k] a
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact hmul ▸ (hE b).mul (hA a)

/-- Transcendence degree over the new coefficient field is unchanged by
ordinary scalar extension of a geometrically integral coordinate ring. -/
theorem trdeg_scalarExtension :
    Algebra.trdeg E (E ⊗[k] A) = Algebra.trdeg k A := by
  obtain ⟨ι, a, ha⟩ := exists_isTranscendenceBasis' k A
  exact (isTranscendenceBasis_scalarExtension (E := E) ha).cardinalMk_eq_trdeg.symm.trans
    ha.cardinalMk_eq_trdeg

end ScalarExtension

section PolynomialLocus

variable {k E ι : Type} [Field k] [Field E] [Algebra k E]

/-- Extending the coefficients of a polynomial ideal does not change its
zero set in the extending field. -/
theorem zeroLocus_map_coeff (I : Ideal (MvPolynomial ι k)) :
    zeroLocus E (I.map (MvPolynomial.map (algebraMap k E))) = zeroLocus E I := by
  ext w
  have hmap (f : MvPolynomial ι k) :
      aeval w (MvPolynomial.map (algebraMap k E) f) = aeval w f :=
    (MvPolynomial.eval₂_eq_eval_map (algebraMap k E) w f).symm
  simp only [MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    exact (hmap f).symm.trans (h _ (Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k E)) hf))
  · intro h f hf
    have hI : I.map (MvPolynomial.map (algebraMap k E)) ≤
        RingHom.ker (aeval (R := E) w).toRingHom :=
      Ideal.map_le_iff_le_comap.mpr fun p hp => (hmap p).trans (h p hp)
    exact hI hf

/-- Base-changing a coordinate quotient gives the quotient by the same
equations after extension of their coefficients. -/
def scalarExtension_quotientEquiv (I : Ideal (MvPolynomial ι k)) :
    E ⊗[k] (MvPolynomial ι k ⧸ I) ≃ₐ[E]
      MvPolynomial ι E ⧸ I.map (MvPolynomial.map (algebraMap k E)) := by
  let e : E ⊗[k] MvPolynomial ι k ≃ₐ[E] MvPolynomial ι E :=
    MvPolynomial.algebraTensorAlgEquiv k E
  let g : MvPolynomial ι k →ₐ[k] E ⊗[k] MvPolynomial ι k :=
    Algebra.TensorProduct.includeRight
  refine (Algebra.TensorProduct.tensorQuotientEquiv E (MvPolynomial ι k) E I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  change I.map (MvPolynomial.map (algebraMap k E)) = (I.map g.toRingHom).map e.toRingHom
  rw [Ideal.map_map]
  have he : MvPolynomial.map (algebraMap k E) = e.toRingHom.comp g.toRingHom := by
    ext i <;> simp [e, g]
  rw [← he]

end PolynomialLocus

/-- The complex Zariski dimension of the locus cut out by a prime ideal
over an algebraically closed coefficient field agrees with the ordinary
transcendence degree of its coordinate ring. -/
theorem zdim_zeroLocus_eq_trdeg {k ι : Type} [Field k] [IsAlgClosed k] [Algebra k ℂ]
    [Finite ι] (I : Ideal (MvPolynomial ι k)) [I.IsPrime] :
    (zdim (zeroLocus ℂ I) : Cardinal) = Algebra.trdeg k (MvPolynomial ι k ⧸ I) := by
  let A := MvPolynomial ι k ⧸ I
  let J := I.map (MvPolynomial.map (algebraMap k ℂ))
  let Z := zeroLocus ℂ J
  let e : ℂ ⊗[k] A ≃ₐ[ℂ] (MvPolynomial ι ℂ ⧸ J) := scalarExtension_quotientEquiv I
  letI : Algebra.FiniteType k A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  letI : NoZeroDivisors (A ⊗[k] ℂ) := noZeroDivisors_tensor_of_isAlgClosed
  letI : Nontrivial (A ⊗[k] ℂ) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k A ℂ
      (algebraMap k A).injective (algebraMap k ℂ).injective
  letI : IsDomain (A ⊗[k] ℂ) := (isDomain_iff_noZeroDivisors_and_nontrivial (α := A ⊗[k] ℂ)).mpr
    ⟨inferInstance, inferInstance⟩
  letI : IsDomain (ℂ ⊗[k] A) :=
    (Algebra.TensorProduct.comm k ℂ A).toMulEquiv.isDomain_iff.mpr inferInstance
  letI : IsDomain (MvPolynomial ι ℂ ⧸ J) :=
    e.toMulEquiv.isDomain_iff.mp inferInstance
  letI : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
  let f : MvPolynomial ι ℂ →ₐ[ℂ] coords Z :=
    aeval fun i => ((zInducing_subtype_val (p := fun x => x ∈ Z)).regular.apply i).coord
  have hf : Function.Surjective f := (zInducing_subtype_val (p := fun x => x ∈ Z)).surjective_aeval
  have hker : RingHom.ker f.toRingHom = J := by
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) J]
    ext p
    change f p = 0 ↔ ∀ x ∈ Z, aeval x p = 0
    constructor
    · intro hp x hx
      have h := congrArg (fun a : coords Z => a.val ⟨x, hx⟩) hp
      change _ = (0 : ℂ) at h
      rw [show (f p).val ⟨x, hx⟩ = aeval x p from coord_mv_aeval_apply _ _ _] at h
      exact h
    · intro hp
      apply Subtype.ext
      funext x
      exact (coord_mv_aeval_apply _ _ _).trans (hp x.val x.property)
  have hd := (Ideal.quotientKerAlgEquivOfSurjective hf).trdeg_eq
  change Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ RingHom.ker f.toRingHom) =
    Algebra.trdeg ℂ (coords Z) at hd
  rw [hker] at hd
  rw [← zeroLocus_map_coeff (E := ℂ) I, cast_zdim]
  exact hd.symm.trans (e.trdeg_eq.symm.trans trdeg_scalarExtension)

/-- In particular, the classical algebraic locus of the original ordinary
point has complex Zariski dimension equal to its transcendence degree. -/
theorem ordinaryLocus_cast_zdim_eq_trdeg {k ι : Type}
    [Field k] [IsAlgClosed k] [Algebra k ℂ] [Finite ι] (v : ι → ℂ) :
    (zdim (zeroLocus ℂ (relationIdeal (R := k) v)) : Cardinal) =
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range v)) := by
  letI : (relationIdeal (R := k) v).IsPrime := RingHom.ker_isPrime (aeval (R := k) v)
  exact (zdim_zeroLocus_eq_trdeg (relationIdeal (R := k) v)).trans (trdeg_ordinary_locus v)

end Bertrand325
