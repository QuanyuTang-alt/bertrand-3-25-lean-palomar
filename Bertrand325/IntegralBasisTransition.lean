module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section

namespace Bertrand325

open Module Matrix

variable {n M : Type} [Fintype n] [DecidableEq n] [AddCommGroup M] [Module ℚ M]

private theorem basis_coordinates_of_integral_span (b c : Basis n ℚ M)
    (hs : Submodule.span ℤ (Set.range b) ≤ Submodule.span ℤ (Set.range c)) :
    ∃ A : Matrix n n ℤ, A.map (algebraMap ℤ ℚ) = c.toMatrix b := by
  have e (j : n) : b j ∈ Submodule.span ℤ (Set.range c) :=
    hs (Submodule.subset_span ⟨j,rfl⟩)
  choose a ha using fun j => ((Submodule.mem_span_range_iff_exists_fun (R := ℤ) (v := (c : n → M))).mp (e j))
  let A : Matrix n n ℤ := fun i j => a j i
  refine ⟨A,?_⟩
  ext i j
  have h : ∑ k, (a j k : ℚ) • c k = b j := by
    simpa only [Int.cast_smul_eq_zsmul] using ha j
  have h' := congrArg (fun x => c.repr x i) h
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
    Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact h'

/-- Two rational bases spanning the same integral lattice have integral,
mutually inverse transition matrices. -/
theorem integralBasisTransition_of_span_eq (b c : Basis n ℚ M)
    (hs : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range c)) :
    ∃ G : Matrix.GeneralLinearGroup n ℤ, G.val.map (algebraMap ℤ ℚ) = b.toMatrix c := by
  obtain ⟨A,hA⟩ := basis_coordinates_of_integral_span c b hs.ge
  obtain ⟨B,hB⟩ := basis_coordinates_of_integral_span b c hs.le
  let f : Matrix n n ℤ →+* Matrix n n ℚ := RingHom.mapMatrix (algebraMap ℤ ℚ)
  have hf : Function.Injective f := by
    intro D E he
    ext i j
    exact Int.cast_injective (congrArg (fun M : Matrix n n ℚ => M i j) he)
  have hAB : A * B = 1 := by
    apply hf
    rw [map_mul,map_one]
    change A.map (algebraMap ℤ ℚ) * B.map (algebraMap ℤ ℚ) = 1
    rw [hA,hB]
    exact Basis.toMatrix_mul_toMatrix_flip b c
  have hBA : B * A = 1 := by
    apply hf
    rw [map_mul,map_one]
    change B.map (algebraMap ℤ ℚ) * A.map (algebraMap ℤ ℚ) = 1
    rw [hA,hB]
    exact Basis.toMatrix_mul_toMatrix_flip c b
  exact ⟨⟨A,B,hAB,hBA⟩,hA⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℚ V] [IsScalarTower ℚ ℂ V]

/-- The same integral transition computes coordinates in both scalar
extensions. It applies in particular to the first period column. -/
theorem complexBasisTransition_of_integral_span_eq (b c : Basis n ℚ M)
    (B C : Basis n ℂ V) (g : M →ₗ[ℚ] V) (hB : ∀ i, B i = g (b i))
    (hC : ∀ i, C i = g (c i))
    (hs : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range c)) :
    ∃ G : Matrix.GeneralLinearGroup n ℤ,
      ∀ x : V, G.val.map (algebraMap ℤ ℂ) *ᵥ C.equivFun x = B.equivFun x := by
  obtain ⟨G,hG⟩ := integralBasisTransition_of_span_eq b c hs
  have e (j : n) : ∑ i, (b.toMatrix c i j : ℂ) • B i = C j := by
    calc
      _ = ∑ i, g (b.toMatrix c i j • b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hB, map_smul]
        exact IsScalarTower.algebraMap_smul ℂ (b.toMatrix c i j) (g (b i))
      _ = g (∑ i, b.toMatrix c i j • b i) := (map_sum g _ _).symm
      _ = C j := by rw [Basis.sum_toMatrix_smul_self,hC]
  have hBC : G.val.map (algebraMap ℤ ℂ) = B.toMatrix C := by
    ext i j
    have hj := congrArg (fun v => B.repr v i) (e j)
    simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
      Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hj
    have hg := congrArg (fun p : Matrix n n ℚ => p i j) hG
    change (G.val i j : ℂ) = _
    rw [← Basis.toMatrix_apply] at hj
    rw [← hj, ← hg]
    rfl
  refine ⟨G,fun x => ?_⟩
  rw [hBC]
  exact Basis.toMatrix_mulVec_repr C B x

end Bertrand325
