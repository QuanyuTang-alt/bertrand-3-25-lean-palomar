module

public import Bertrand325.KummerMergedPeriods
public import Bertrand325.KummerFiltration
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open Module

variable {ι : Type} [Fintype ι] (L : ι → ℂ)

/-- The true cohomological basis coordinates have a sign on endpoint terms,
so that each actual endpoint class has path period positive one. -/
def kummerMergedBasisCoordinates : KummerMergedCohomology L ≃ₗ[ℂ] (Option ι → ℂ) :=
  ((kummerMergedCoordinates L).trans
    ((LinearEquiv.refl ℂ ℂ).prodCongr (LinearEquiv.neg ℂ : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)))).trans
      (LinearEquiv.piOptionEquivProd ℂ (M := fun _ : Option ι ↦ ℂ)).symm

/-- An actual basis of the merged relative Kähler cohomology, not of an
unrelated abstract vector space. -/
def kummerMergedBasis : Basis (Option ι) ℂ (KummerMergedCohomology L) :=
  Basis.ofEquivFun (kummerMergedBasisCoordinates L)

/-- The first basis class is represented by the actual differential dT/T. -/
theorem kummerMergedBasis_none : kummerMergedBasis L none = kummerMergedLogClass L := by
  classical
  apply (kummerMergedBasisCoordinates L).injective
  rw [show kummerMergedBasisCoordinates L (kummerMergedBasis L none) = Pi.single none 1 from
    (funext fun j ↦ by
      simpa only [kummerMergedBasis, ← Basis.ofEquivFun_repr_apply,Pi.single_apply,eq_comm] using
        (kummerMergedBasis L).repr_self_apply none j)]
  funext j
  cases j with
  | none => rfl
  | some i =>
    change 0 = -(kummerKaehlerH1Equiv ℂ (Units.mk0 (Complex.exp (L i))
      (Complex.exp_ne_zero (L i))) (Submodule.Quotient.mk (laurentDlog ℂ,0))).2
    rw [kummerKaehlerH1Equiv_mk,laurentDlogCoord_dlog]
    rw [show (1 : LaurentPolynomial ℂ) = LaurentPolynomial.C 1 from (map_one _).symm,
      laurentPrimitive_C]
    simp

/-- Every other basis class is the actual unit endpoint class in its own fiber. -/
theorem kummerMergedBasis_some [DecidableEq ι] (i : ι) :
    kummerMergedBasis L (some i) = kummerMergedEndpointClass L i := by
  apply (kummerMergedBasisCoordinates L).injective
  have hb (j : Option ι) : kummerMergedBasisCoordinates L (kummerMergedBasis L (some i)) j =
      if some i=j then 1 else 0 := by
    simpa only [kummerMergedBasis, ← Basis.ofEquivFun_repr_apply,Pi.single_apply,eq_comm] using
      (kummerMergedBasis L).repr_self_apply (some i) j
  funext j
  rw [hb]
  cases j with
  | none => rfl
  | some j =>
    change (if some i=some j then 1 else 0) =
      -((kummerKaehlerH1Equiv ℂ _) ((kummerKaehlerH1Equiv ℂ _).symm (0,if j=i then -1 else 0))).2
    rw [LinearEquiv.apply_symm_apply]
    by_cases h : i=j <;> simp [h,eq_comm]

/-- Exact dimension of the real merged cohomology, including the empty family.
This is not a Mumford–Tate group dimension claim. -/
theorem kummerMerged_finrank : Module.finrank ℂ (KummerMergedCohomology L) = 1+Fintype.card ι := by
  rw [Module.finrank_eq_card_basis (kummerMergedBasis L),Fintype.card_option]
  omega

/-- The integral of any actual class written in the manuscript's source-sign
basis, for arbitrary finite logarithm indices. -/
theorem kummerMergedPeriod_basisCoordinates (v : KummerMergedCohomology L) :
    kummerMergedPeriod L v =
      (kummerMergedBasisCoordinates L v none*theta,
       fun i ↦ kummerMergedBasisCoordinates L v none*L i +
         kummerMergedBasisCoordinates L v (some i)) := by
  rw [kummerMergedPeriod_coordinates]
  apply Prod.ext
  · rfl
  · funext i
    change _ = _ + -_
    exact sub_eq_add_neg _ _

/-- A rational coefficient row applied to the actual logarithmic and endpoint
cohomology basis. This does not claim an unconstructed mixed-Hodge functor. -/
def kummerMergedRationalClass (a : Option ι → ℚ) : KummerMergedCohomology L :=
  (kummerMergedBasisCoordinates L).symm (fun i ↦ (a i : ℂ))

/-- The manuscript's rational Hodge-row equation, derived from the actual
cohomology pairing by contracting its actual period vector. -/
theorem kummerMergedRationalClass_period (a : Option ι → ℚ) :
    kummerMergedPeriod L (kummerMergedRationalClass L a) =
      ((a none : ℂ)*theta,fun i ↦ (a none : ℂ)*L i+(a (some i) : ℂ)) := by
  rw [kummerMergedPeriod_basisCoordinates]
  simp only [kummerMergedRationalClass,LinearEquiv.apply_symm_apply]

/-- The rational first-row contraction is faithful under precisely the source
rational independence premise. No algebraic independence or MT rank is assumed. -/
theorem kummerMerged_no_rational_firstRow_kernel
    (hL : LinearIndependent ℚ (Option.elim' theta L)) (a : Option ι → ℚ)
    (ha : (a none : ℂ)*theta+∑ i, (a (some i) : ℂ)*L i=0) : a=0 := by
  apply funext
  intro i
  apply Fintype.linearIndependent_iff.mp hL a _ i
  rw [Fintype.sum_option]
  simpa only [Option.elim'_none,Option.elim'_some,← Rat.cast_smul_eq_qsmul ℂ,smul_eq_mul] using ha

end Bertrand325
