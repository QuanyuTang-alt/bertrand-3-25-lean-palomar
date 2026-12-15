module

public import Bertrand325.KummerRelativePeriods
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325

variable {ι : Type} (L : ι → ℂ)

/-- The true logarithmic coefficient of a relative cohomology class. -/
def kummerLogCoefficient (i : ι) : (KummerKaehlerH1 ℂ (Units.mk0 (Complex.exp (L i)) (Complex.exp_ne_zero (L i)))) →ₗ[ℂ] ℂ :=
  (LinearMap.fst ℂ ℂ ℂ).comp (kummerKaehlerH1Equiv ℂ
    (Units.mk0 (Complex.exp (L i)) (Complex.exp_ne_zero (L i)))).toLinearMap

/-- Actual tuples of relative cohomology classes sharing one logarithmic
coefficient. The explicit common coordinate retains the Tate class when ι is empty.
This is the cohomological fiber product dual to identifying the homological loops;
no claim about suspension purity or a mixed Hodge functor is made here. -/
def kummerMergeDifference : (ℂ × ((i : ι) → KummerKaehlerH1 ℂ
    (Units.mk0 (Complex.exp (L i)) (Complex.exp_ne_zero (L i))))) →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi (fun i ↦ (kummerLogCoefficient L i).comp
    ((LinearMap.proj i).comp (LinearMap.snd ℂ _ _)) - LinearMap.fst ℂ _ _)

abbrev KummerMergedCohomology := LinearMap.ker (kummerMergeDifference L)

@[simp] theorem mem_KummerMergedCohomology (v : ℂ × ((i : ι) → KummerKaehlerH1 ℂ
    (Units.mk0 (Complex.exp (L i)) (Complex.exp_ne_zero (L i))))) :
    v ∈ KummerMergedCohomology L ↔ ∀ i, kummerLogCoefficient L i (v.2 i)=v.1 := by
  rw [LinearMap.mem_ker]
  change (fun i ↦ kummerLogCoefficient L i (v.2 i)-v.1) = 0 ↔ _
  simp only [funext_iff,Pi.zero_apply,sub_eq_zero]

/-- The real merged Kummer cohomology has one common logarithmic coefficient
and an arbitrary endpoint coefficient for each actual fiber. -/
def kummerMergedCoordinates : KummerMergedCohomology L ≃ₗ[ℂ] ℂ × (ι → ℂ) where
  toFun v := (v.1.1,fun i ↦ (kummerKaehlerH1Equiv ℂ _ (v.1.2 i)).2)
  invFun v := ⟨(v.1,fun i ↦ (kummerKaehlerH1Equiv ℂ _).symm (v.1,v.2 i)),by
    apply (mem_KummerMergedCohomology L _).mpr
    intro i
    change ((kummerKaehlerH1Equiv ℂ _) ((kummerKaehlerH1Equiv ℂ _).symm (v.1,v.2 i))).1=v.1
    rw [LinearEquiv.apply_symm_apply]⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      apply (kummerKaehlerH1Equiv ℂ _).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Prod.ext
      · exact ((mem_KummerMergedCohomology L _).mp v.2 i).symm
      · rfl
  right_inv v := by
    apply Prod.ext
    · rfl
    · funext i
      change ((kummerKaehlerH1Equiv ℂ _) ((kummerKaehlerH1Equiv ℂ _).symm (v.1,v.2 i))).2 = v.2 i
      rw [LinearEquiv.apply_symm_apply]
  map_add' v w := by
    apply Prod.ext
    · rfl
    · funext i
      change (kummerKaehlerH1Equiv ℂ _ (v.1.2 i+w.1.2 i)).2 =
        (kummerKaehlerH1Equiv ℂ _ (v.1.2 i)).2+(kummerKaehlerH1Equiv ℂ _ (w.1.2 i)).2
      rw [map_add]
      rfl
  map_smul' c v := by
    apply Prod.ext
    · rfl
    · funext i
      change (kummerKaehlerH1Equiv ℂ _ (c • v.1.2 i)).2 = c • (kummerKaehlerH1Equiv ℂ _ (v.1.2 i)).2
      rw [map_smul]
      rfl

/-- The true merged period pairing: the common Tate period and the integral
on the chosen path in each actual relative Kähler cohomology fiber. -/
def kummerMergedPeriod : KummerMergedCohomology L →ₗ[ℂ] ℂ × (ι → ℂ) where
  toFun v := (v.1.1*theta,fun i ↦ (kummerRelativePeriod (L i) (v.1.2 i)).1)
  map_add' v w := by
    apply Prod.ext
    · change (v.1.1+w.1.1)*theta=v.1.1*theta+w.1.1*theta; ring
    · funext i; simp only [Submodule.coe_add,Prod.snd_add,Pi.add_apply,map_add,Prod.fst_add]
  map_smul' c v := by
    apply Prod.ext
    · change (c*v.1.1)*theta=c*(v.1.1*theta); ring
    · funext i
      change (kummerRelativePeriod (L i) (c • v.1.2 i)).1 = c • (kummerRelativePeriod (L i) (v.1.2 i)).1
      rw [map_smul]
      rfl

/-- Every entry of the merged comparison is calculated from the actual fiber
integrals, not assumed as an abstract matrix entry. -/
theorem kummerMergedPeriod_coordinates (v : KummerMergedCohomology L) :
    kummerMergedPeriod L v =
      ((kummerMergedCoordinates L v).1*theta,
        fun i ↦ (kummerMergedCoordinates L v).1*L i-(kummerMergedCoordinates L v).2 i) := by
  apply Prod.ext
  · rfl
  · funext i
    change (kummerRelativePeriod (L i) (v.1.2 i)).1 =
      v.1.1*L i-(kummerKaehlerH1Equiv ℂ _ (v.1.2 i)).2
    unfold kummerRelativePeriod
    change (kummerKaehlerH1Equiv ℂ _ (v.1.2 i)).1*L i-(kummerKaehlerH1Equiv ℂ _ (v.1.2 i)).2 = _
    rw [show (kummerKaehlerH1Equiv ℂ _ (v.1.2 i)).1 = v.1.1 from (mem_KummerMergedCohomology L _).mp v.2 i]

/-- Nondegeneracy of the true merged period pairing, including the empty family. -/
theorem kummerMergedPeriod_bijective : Function.Bijective (kummerMergedPeriod L) := by
  let E := kummerMergedCoordinates L
  let M : ℂ × (ι → ℂ) → ℂ × (ι → ℂ) := fun v ↦ (v.1*theta,fun i ↦ v.1*L i-v.2 i)
  let N : ℂ × (ι → ℂ) → ℂ × (ι → ℂ) := fun v ↦ (v.1/theta,fun i ↦ v.1/theta*L i-v.2 i)
  have hleft : Function.LeftInverse N M := by
    rintro ⟨c,v⟩
    apply Prod.ext
    · exact mul_div_cancel_right₀ c theta_ne_zero
    · funext i
      change c*theta/theta*L i-(c*L i-v i)=v i
      rw [mul_div_cancel_right₀ _ theta_ne_zero]
      ring
  have hright : Function.RightInverse N M := by
    rintro ⟨c,v⟩
    apply Prod.ext
    · exact div_mul_cancel₀ c theta_ne_zero
    · funext i
      change c/theta*L i-(c/theta*L i-v i)=v i
      ring
  have he : kummerMergedPeriod L = M ∘ E := funext (kummerMergedPeriod_coordinates L)
  rw [he]
  exact ⟨hleft.injective.comp E.injective,hright.surjective.comp E.surjective⟩

/-- The true merged integral equivalence on the computed cohomological fiber product. -/
def kummerMergedPeriodEquiv : KummerMergedCohomology L ≃ₗ[ℂ] ℂ × (ι → ℂ) :=
  LinearEquiv.ofBijective (kummerMergedPeriod L) (kummerMergedPeriod_bijective L)

/-- The actual merged logarithmic class, with every fiber represented by dT/T. -/
def kummerMergedLogClass : KummerMergedCohomology L :=
  ⟨(1,fun _ ↦ Submodule.Quotient.mk (laurentDlog ℂ,0)),by
    apply (mem_KummerMergedCohomology L _).mpr
    intro i
    change (kummerKaehlerH1Equiv ℂ (Units.mk0 (Complex.exp (L i))
      (Complex.exp_ne_zero (L i))) (Submodule.Quotient.mk (laurentDlog ℂ,0))).1=1
    rw [kummerKaehlerH1Equiv_mk,laurentDlogCoord_dlog]
    simp⟩

/-- A real endpoint basis class in one specified relative cohomology fiber. -/
def kummerMergedEndpointClass [DecidableEq ι] (j : ι) : KummerMergedCohomology L :=
  ⟨(0,fun i ↦ (kummerKaehlerH1Equiv ℂ _).symm (0,if i=j then -1 else 0)),by
    apply (mem_KummerMergedCohomology L _).mpr
    intro i
    change ((kummerKaehlerH1Equiv ℂ _) ((kummerKaehlerH1Equiv ℂ _).symm _)).1=0
    rw [LinearEquiv.apply_symm_apply]⟩

/-- The common logarithmic class has the actual first row `(θ,L)`. -/
theorem kummerMergedPeriod_logClass :
    kummerMergedPeriod L (kummerMergedLogClass L) = (theta,L) := by
  apply Prod.ext
  · change (1:ℂ)*theta=theta; exact one_mul _
  · funext i
    exact congrArg Prod.fst (kummerRelativePeriod_dlog (L i))

/-- Actual endpoint classes have the identity matrix as their path periods and
zero Tate period, as in the manuscript's displayed Kummer comparison. -/
theorem kummerMergedPeriod_endpointClass [DecidableEq ι] (j : ι) :
    kummerMergedPeriod L (kummerMergedEndpointClass L j) = (0,Pi.single j 1) := by
  rw [kummerMergedPeriod_coordinates]
  apply Prod.ext
  · change (0:ℂ)*theta=0; exact zero_mul _
  · funext i
    change 0*L i-((kummerKaehlerH1Equiv ℂ _) ((kummerKaehlerH1Equiv ℂ _).symm (0,if i=j then -1 else 0))).2 = _
    rw [LinearEquiv.apply_symm_apply]
    by_cases h : i=j <;> simp [h]

end Bertrand325
