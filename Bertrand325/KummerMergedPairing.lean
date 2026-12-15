module

public import Bertrand325.KummerMergedBasis
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open Module

variable {ι : Type} [Fintype ι] (L : ι → ℂ)

/-- Contract a true merged cohomology integral against the finite path/loop
coordinate vector. This is the computed finite comparison pairing; it does not
identify these coordinates with a geometric Betti cohomology functor. -/
def kummerMergedIntegralPairing (v : KummerMergedCohomology L) :
    (Option ι → ℂ) →ₗ[ℂ] ℂ where
  toFun h := (kummerMergedPeriod L v).1*h none+
    ∑ i, (kummerMergedPeriod L v).2 i*h (some i)
  map_add' h k := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    abel
  map_smul' c h := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ c,← Finset.mul_sum]
    ring

/-- The actual logarithmic cohomology class pairs to the precise first row
which occurs in the manuscript's Kummer Hodge filtration. -/
theorem kummerMergedIntegralPairing_logClass (h : Option ι → ℂ) :
    kummerMergedIntegralPairing L (kummerMergedLogClass L) h =
      theta*h none+∑ i, L i*h (some i) := by
  change (kummerMergedPeriod L (kummerMergedLogClass L)).1*h none+
    ∑ i, (kummerMergedPeriod L (kummerMergedLogClass L)).2 i*h (some i) = _
  rw [kummerMergedPeriod_logClass]

/-- The true endpoint class pairs against precisely its associated path. -/
theorem kummerMergedIntegralPairing_endpointClass [DecidableEq ι] (i : ι)
    (h : Option ι → ℂ) :
    kummerMergedIntegralPairing L (kummerMergedEndpointClass L i) h = h (some i) := by
  change (kummerMergedPeriod L (kummerMergedEndpointClass L i)).1*h none+
    ∑ j, (kummerMergedPeriod L (kummerMergedEndpointClass L i)).2 j*h (some j) = _
  rw [kummerMergedPeriod_endpointClass]
  simp [Pi.single_apply]

/-- The first-row hyperplane is defined using the actual dlog integral pairing,
not a freely specified comparison matrix. -/
def kummerMergedFirstRowKernel : Submodule ℂ (Option ι → ℂ) :=
  (kummerMergedIntegralPairing L (kummerMergedLogClass L)).ker

/-- Its path-coordinate projection is an equivalence, because the actual Tate
period is nonzero. This supplies its exact dimension without a rank assumption. -/
def kummerMergedFirstRowCoordinates : kummerMergedFirstRowKernel L ≃ₗ[ℂ] (ι → ℂ) where
  toFun v := fun i ↦ v.1 (some i)
  invFun v := ⟨Option.elim' (-(∑ i, L i*v i)/theta) v,by
    rw [kummerMergedFirstRowKernel,LinearMap.mem_ker,kummerMergedIntegralPairing_logClass]
    change theta*(-(∑ i, L i*v i)/theta)+∑ i, L i*v i=0
    rw [mul_div_cancel₀ _ theta_ne_zero]
    ring⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | some i => rfl
    | none =>
      have h := v.2
      change v.1 ∈ (kummerMergedIntegralPairing L (kummerMergedLogClass L)).ker at h
      rw [LinearMap.mem_ker,kummerMergedIntegralPairing_logClass] at h
      change -(∑ i, L i*v.1 (some i))/theta=v.1 none
      apply (div_eq_iff theta_ne_zero).mpr
      linear_combination -h
  right_inv v := rfl
  map_add' v w := rfl
  map_smul' c v := rfl

/-- Dimension of the true integral first-row kernel (not of the MT group). -/
theorem kummerMergedFirstRow_finrank :
    Module.finrank ℂ (kummerMergedFirstRowKernel L) = Fintype.card ι := by
  rw [(kummerMergedFirstRowCoordinates L).finrank_eq]
  exact Module.finrank_fintype_fun_eq_card ℂ

/-- Rational vectors in this actually computed first-row kernel vanish under
the source rational independence premise, with no algebraic independence input. -/
theorem kummerMergedFirstRow_no_rational_vector
    (hL : LinearIndependent ℚ (Option.elim' theta L)) (a : Option ι → ℚ)
    (ha : (fun i ↦ (a i : ℂ)) ∈ kummerMergedFirstRowKernel L) : a=0 := by
  rw [kummerMergedFirstRowKernel,LinearMap.mem_ker,kummerMergedIntegralPairing_logClass] at ha
  apply kummerMerged_no_rational_firstRow_kernel L hL a
  simpa only [mul_comm] using ha

/-- Every individual path coordinate is detected by the true integral pairing. -/
theorem kummerMergedIntegralPairing_single [DecidableEq ι]
    (v : KummerMergedCohomology L) (j : Option ι) :
    kummerMergedIntegralPairing L v (Pi.single j 1) =
      Option.elim' (kummerMergedPeriod L v).1 (kummerMergedPeriod L v).2 j := by
  cases j with
  | none => simp [kummerMergedIntegralPairing,Pi.single_apply]
  | some j => simp [kummerMergedIntegralPairing,Pi.single_apply]

/-- The actual pairing has no left radical, by the proved true period
nondegeneracy, rather than by a postulated comparison-rank hypothesis. -/
theorem kummerMergedIntegralPairing_left_nondegenerate
    (v : KummerMergedCohomology L) (hv : ∀ h, kummerMergedIntegralPairing L v h=0) : v=0 := by
  classical
  apply (kummerMergedPeriod L).map_eq_zero_iff
    (kummerMergedPeriod_bijective L).1 |>.mp
  apply Prod.ext
  · change (kummerMergedPeriod L v).1=0
    simpa only [kummerMergedIntegralPairing_single,Option.elim'_none] using hv (Pi.single none 1)
  · funext i
    change (kummerMergedPeriod L v).2 i=0
    simpa only [kummerMergedIntegralPairing_single,Option.elim'_some] using hv (Pi.single (some i) 1)

/-- The actual pairing has no right radical. In particular the path coordinates
are not merely a formal array with assumed perfectness. -/
theorem kummerMergedIntegralPairing_right_nondegenerate
    (h : Option ι → ℂ) (hh : ∀ v, kummerMergedIntegralPairing L v h=0) : h=0 := by
  classical
  funext j
  cases j with
  | some i => exact (kummerMergedIntegralPairing_endpointClass L i h) ▸ hh (kummerMergedEndpointClass L i)
  | none =>
    obtain ⟨v,hv⟩ := (kummerMergedPeriod_bijective L).2 ((1:ℂ),(0:ι → ℂ))
    have hp := hh v
    change (kummerMergedPeriod L v).1*h none+∑ i, (kummerMergedPeriod L v).2 i*h (some i)=0 at hp
    rw [hv] at hp
    simpa using hp

/-- The actual Tate loop vector does not lie in the first-row hyperplane. -/
theorem kummerMergedFirstRow_tate_not_mem [DecidableEq ι] :
    Pi.single none (1:ℂ) ∉ kummerMergedFirstRowKernel L := by
  classical
  rw [kummerMergedFirstRowKernel,LinearMap.mem_ker,kummerMergedIntegralPairing_logClass]
  simpa [Pi.single_apply] using theta_ne_zero

/-- Every path/loop coordinate vector has a unique decomposition into its
actual Tate component and the computed first-row kernel, providing the
underlying complex filtered splitting without an extra rank assumption. -/
theorem kummerMergedFirstRow_decomposition [DecidableEq ι] (h : Option ι → ℂ) :
    ∃! c : ℂ, h-c • Pi.single none (1:ℂ) ∈ kummerMergedFirstRowKernel L := by
  classical
  let A := kummerMergedIntegralPairing L (kummerMergedLogClass L)
  have hA : A (Pi.single none (1:ℂ)) = theta := by
    rw [kummerMergedIntegralPairing_logClass]
    simp [Pi.single_apply]
  refine ⟨A h/theta,?_,?_⟩
  · change A (h-(A h/theta) • Pi.single none (1:ℂ))=0
    rw [map_sub,map_smul,hA]
    change A h-A h/theta*theta=0
    rw [div_mul_cancel₀ _ theta_ne_zero,sub_self]
  · intro c hc
    change A (h-c • Pi.single none (1:ℂ))=0 at hc
    rw [map_sub,map_smul,hA] at hc
    change A h-c*theta=0 at hc
    apply (eq_div_iff theta_ne_zero).mpr
    exact (sub_eq_zero.mp hc).symm

end Bertrand325
