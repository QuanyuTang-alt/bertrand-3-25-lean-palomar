module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial
open scoped TensorProduct

variable {E σ : Type} [Field E]

abbrev AffinePolynomialOpen (d : MvPolynomial σ E) := Localization.Away d

/-- The principal open in affine space is smooth over its coefficient field. -/
theorem affinePolynomialOpen_smooth (d : MvPolynomial σ E) [Finite σ] :
    Algebra.Smooth E (AffinePolynomialOpen d) := by
  letI : Algebra.Smooth E (MvPolynomial σ E) := ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth (MvPolynomial σ E) (AffinePolynomialOpen d) :=
    Algebra.Smooth.of_isLocalization_Away d
  exact Algebra.Smooth.comp E (MvPolynomial σ E) (AffinePolynomialOpen d)

/-- Localizing affine space at a nonzero polynomial stays integral after
scalar extension to any field. -/
theorem affinePolynomialOpen_geometric (d : MvPolynomial σ E) (hd : d ≠ 0)
    (F : Type) [Field F] [Algebra E F] : IsDomain (AffinePolynomialOpen d ⊗[E] F) := by
  let B := MvPolynomial σ E
  let R := MvPolynomial σ F
  let A := AffinePolynomialOpen d
  let C := F ⊗[E] B
  let D := F ⊗[E] A
  let e : C ≃ₐ[F] R := MvPolynomial.algebraTensorAlgEquiv E F
  let r : C := Algebra.TensorProduct.includeRight (R := E) (A := F) d
  have hr : r ≠ 0 := by
    intro hz
    have hh : e.symm (map (algebraMap E F) d) = r :=
      MvPolynomial.algebraTensorAlgEquiv_symm_map E F d
    apply hd
    apply MvPolynomial.map_injective (algebraMap E F) (RingHom.injective _)
    apply e.symm.injective
    rw [hh, hz, map_zero, map_zero]
  let : IsDomain C := e.injective.isDomain _
  letI : IsDomain (Localization.Away r) := Localization.Away.isDomain hr
  let f : D ≃ₐ[F] Localization.Away r :=
    IsLocalization.Away.tensorProductEquivTMulRight E F d A
  exact (f.injective.comp (Algebra.TensorProduct.comm E A F).injective).isDomain
    (f.toRingHom.comp (Algebra.TensorProduct.comm E A F).toRingHom)

/-- The variables and the inverse of the defining polynomial give the standard
closed affine coordinates on the principal open. -/
def affinePolynomialOpenCoord (d : MvPolynomial σ E) : Option σ → AffinePolynomialOpen d
  | none => IsLocalization.Away.invSelf (S := AffinePolynomialOpen d) d
  | some i => algebraMap (MvPolynomial σ E) (AffinePolynomialOpen d) (X i)

/-- Evaluation of the affine coordinates at a point of the principal open. -/
def affinePolynomialOpenPoint {F : Type} [Field F] [Algebra E F] (d : MvPolynomial σ E)
    (x : σ → F) (hx : aeval x d ≠ 0) : AffinePolynomialOpen d →ₐ[E] F :=
  IsLocalization.Away.liftAlgHom d (f := aeval x) (isUnit_iff_ne_zero.mpr hx)

@[simp] theorem affinePolynomialOpenPoint_map (d : MvPolynomial σ E) {F : Type}
    [Field F] [Algebra E F] (x : σ → F) (hx : aeval x d ≠ 0) (P : MvPolynomial σ E) :
    affinePolynomialOpenPoint d x hx (algebraMap _ _ P) = aeval x P := by
  simp [affinePolynomialOpenPoint]

@[simp] theorem affinePolynomialOpenPoint_inv (d : MvPolynomial σ E) {F : Type}
    [Field F] [Algebra E F] (x : σ → F) (hx : aeval x d ≠ 0) :
    affinePolynomialOpenPoint d x hx (affinePolynomialOpenCoord d none) = (aeval x d)⁻¹ := by
  have h := congrArg (affinePolynomialOpenPoint d x hx)
    (IsLocalization.Away.mul_invSelf (S := AffinePolynomialOpen d) d)
  rw [map_mul, map_one, affinePolynomialOpenPoint_map] at h
  exact eq_inv_of_mul_eq_one_right h

theorem affinePolynomialOpenCoord_adjoin (d : MvPolynomial σ E) :
    Algebra.adjoin E (Set.range (affinePolynomialOpenCoord d)) = ⊤ := by
  let A := AffinePolynomialOpen d
  let T := Algebra.adjoin E (Set.range (affinePolynomialOpenCoord d))
  apply top_unique
  intro x _
  have hgen (i : σ) : algebraMap (MvPolynomial σ E) A (X i) ∈ T :=
    Algebra.subset_adjoin ⟨some i, rfl⟩
  have h₁ (P : MvPolynomial σ E) : algebraMap (MvPolynomial σ E) A P ∈ T := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      change algebraMap (MvPolynomial σ E) A (algebraMap E (MvPolynomial σ E) c) ∈ T
      rw [← IsScalarTower.algebraMap_apply E (MvPolynomial σ E) A]
      exact T.algebraMap_mem c
    | add P Q hP hQ =>
      rw [map_add]
      exact T.add_mem hP hQ
    | mul_X P i hP =>
      rw [map_mul]
      exact T.mul_mem hP (hgen i)
  let y : A := IsLocalization.Away.invSelf d
  have hy : y ∈ T := Algebra.subset_adjoin ⟨none, rfl⟩
  have hunit := IsLocalization.Away.mul_invSelf (S := A) d
  obtain ⟨n, P, hP⟩ := IsLocalization.Away.surj d x
  have hx : x = algebraMap (MvPolynomial σ E) A P * y ^ n := by
    rw [← hP, mul_assoc, ← mul_pow, hunit, one_pow, mul_one]
  rw [hx]
  exact T.mul_mem (h₁ P) (T.pow_mem hy n)

/-- Algebraic functions on a principal open are continuous in its complex
coordinate chart. -/
theorem affinePolynomialOpenPoint_continuous [Algebra E ℂ]
    (d : MvPolynomial σ E) (r : AffinePolynomialOpen d) :
    Continuous (fun x : {x : σ → ℂ // aeval x d ≠ 0} =>
      affinePolynomialOpenPoint d x.1 x.2 r) := by
  obtain ⟨n, P, hP⟩ := IsLocalization.Away.surj d r
  have h (x : {x : σ → ℂ // aeval x d ≠ 0}) :
      affinePolynomialOpenPoint d x.1 x.2 r = aeval x.1 P / aeval x.1 d ^ n := by
    apply (eq_div_iff (pow_ne_zero _ x.2)).mpr
    have hh := congrArg (affinePolynomialOpenPoint d x.1 x.2) hP
    simpa only [map_mul, map_pow, affinePolynomialOpenPoint_map] using hh
  have hc (Q : MvPolynomial σ E) : Continuous (fun x : σ → ℂ => aeval x Q) := by
    simpa only [aeval_def, eval_map] using
      (MvPolynomial.continuous_eval (map (algebraMap E ℂ) Q))
  rw [funext h]
  exact ((hc P).comp continuous_subtype_val).div
    (((hc d).comp continuous_subtype_val).pow n) (fun x => pow_ne_zero _ x.2)

end Bertrand325
