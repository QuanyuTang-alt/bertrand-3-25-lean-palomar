module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bertrand325

/-- A nonzero element of a finite-type domain over an algebraically closed
field is nonzero at some rational point. -/
theorem exists_algHom_ne_zero {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    {x : A} (hx : x ≠ 0) : ∃ f : A →ₐ[k] k, f x ≠ 0 := by
  classical
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have hrad : x ∉ (⊥ : Ideal A).radical := by
    intro h
    obtain ⟨n, hn⟩ := h
    exact (pow_ne_zero n hx) (by simpa using hn)
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf] at hrad
  push_neg at hrad
  obtain ⟨I, hI, hxI⟩ := hrad
  letI : I.IsMaximal := hI.2
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  letI : Module.Finite k (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  letI : Algebra.IsAlgebraic k (A ⧸ I) := inferInstance
  let g : (A ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨g.comp (Ideal.Quotient.mkₐ k I), ?_⟩
  intro h
  apply hxI
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact g.injective (by simpa using h)

/-- Specializing the left factor at a rational point is an algebra homomorphism. -/
def tensorSpecialize {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] k) : A ⊗[k] B →ₐ[k] B :=
  Algebra.TensorProduct.lift ((Algebra.ofId k B).comp f) (AlgHom.id k B)
    (fun _ _ => Commute.all _ _)

/-- A basis coordinate commutes with specialization in the other factor. -/
theorem repr_tensorSpecialize {k A B ι : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [DecidableEq ι] (b : Module.Basis ι k B)
    (f : A →ₐ[k] k) (x : A ⊗[k] B) (i : ι) :
    b.repr (tensorSpecialize f x) i =
      f (TensorProduct.equivFinsuppOfBasisRight b x i) := by
  induction x with
  | tmul a c =>
    change b.repr ((algebraMap k B) (f a) * c) i = _
    rw [← Algebra.smul_def, map_smul]
    simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul,
      smul_eq_mul, mul_comm]
  | add x y hx hy => simp [hx, hy]

/-- The tensor product of a finite-type domain and any domain over an
algebraically closed field has no zero divisors. In particular, products of
irreducible affine loci remain irreducible. -/
theorem noZeroDivisors_tensor_of_isAlgClosed {k A B : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra k B] : NoZeroDivisors (A ⊗[k] B) := by
  classical
  let b := Module.Free.chooseBasis k B
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  have find : ∀ x : A ⊗[k] B, x ≠ 0 → ∃ i, e x i ≠ 0 := by
    intro x hx
    by_contra h
    push Not at h
    apply hx
    apply e.injective
    ext i
    simp [h i]
  refine ⟨fun {x y} hxy => ?_⟩
  by_cases hx : x = 0
  · exact Or.inl hx
  by_cases hy : y = 0
  · exact Or.inr hy
  obtain ⟨i, hi⟩ := find x hx
  obtain ⟨j, hj⟩ := find y hy
  obtain ⟨f, hf⟩ := exists_algHom_ne_zero (k := k) (mul_ne_zero hi hj)
  have hfi : f (e x i) ≠ 0 := by
    intro h
    apply hf
    simp [map_mul, h]
  have hfj : f (e y j) ≠ 0 := by
    intro h
    apply hf
    simp [map_mul, h]
  have hsx : tensorSpecialize f x ≠ 0 := by
    intro h
    apply hfi
    rw [← repr_tensorSpecialize b f x i, h]
    simp
  have hsy : tensorSpecialize f y ≠ 0 := by
    intro h
    apply hfj
    rw [← repr_tensorSpecialize b f y j, h]
    simp
  exact False.elim ((mul_ne_zero hsx hsy) (by rw [← map_mul, hxy, map_zero]))

/-- An algebraic domain cannot acquire a nonzero kernel under a morphism
that is injective on its coefficient ring. -/
theorem injective_of_algebraic_over_injective_base {R A B : Type*}
    [CommRing R] [CommRing A] [IsDomain A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.IsAlgebraic R A]
    (f : A →ₐ[R] B) (hR : Function.Injective (algebraMap R B)) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  by_contra h
  obtain ⟨r, hr, y, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) x).exists_ne_zero_dvd
    (mem_nonZeroDivisors_iff_ne_zero.mpr h)
  apply hr
  apply hR
  rw [map_zero, ← f.commutes r, hy, map_mul, hx, zero_mul]

end Bertrand325
