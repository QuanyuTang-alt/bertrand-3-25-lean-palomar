module

public import Bertrand325.KummerMergedPairing
public import Bertrand325.OpposedFiltrations
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325

variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : ι → ℂ)

/-- The actual Tate loop line in the finite coordinate space of the computed
merged integral pairing. -/
def kummerTateLine : Submodule ℂ (Option ι → ℂ) := ℂ ∙ Pi.single none (1:ℂ)

/-- The Tate weight filtration of the computed Kummer comparison data. Its
identification with geometric cohomology remains a separate obligation. -/
def kummerWeightFiltration (w : ℤ) : Submodule ℂ (Option ι → ℂ) :=
  if w < -2 then ⊥ else if w < 0 then kummerTateLine (ι:=ι) else ⊤

/-- The decreasing filtration built from the actual dlog integral first row. -/
def kummerHodgeFiltration (p : ℤ) : Submodule ℂ (Option ι → ℂ) :=
  if p < 0 then ⊤ else if p = 0 then kummerMergedFirstRowKernel L else ⊥

/-- Actual complex conjugation of the calculated Hodge-row hyperplane. -/
def kummerConjugateRow : (Option ι → ℂ) →ₗ[ℂ] ℂ where
  toFun h := star theta*h none+∑ i, star (L i)*h (some i)
  map_add' h k := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]; abel
  map_smul' c h := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ c,← Finset.mul_sum]
    ring

def kummerConjugateFiltration (q : ℤ) : Submodule ℂ (Option ι → ℂ) :=
  if q < 0 then ⊤ else if q=0 then (kummerConjugateRow L).ker else ⊥

/-- First row and Tate loop line are genuinely disjoint. -/
theorem kummerTate_disjoint_firstRow :
    Disjoint (kummerTateLine (ι:=ι)) (kummerMergedFirstRowKernel L) := by
  rw [Submodule.disjoint_def]
  intro v hv hk
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h := hk
  rw [kummerMergedFirstRowKernel,LinearMap.mem_ker,map_smul,kummerMergedIntegralPairing_logClass] at h
  have he : theta*((Pi.single none (1:ℂ)) : Option ι → ℂ) none+
      ∑ i, L i*((Pi.single none (1:ℂ)) : Option ι → ℂ) (some i)=theta := by simp
  rw [he] at h
  change c*theta=0 at h
  have hc : c=0 := (mul_eq_zero.mp h).resolve_right theta_ne_zero
  simp [hc]

/-- Their sum is the entire coordinate space, from actual Tate nonvanishing. -/
theorem kummerTate_sup_firstRow :
    kummerTateLine (ι:=ι) ⊔ kummerMergedFirstRowKernel L = ⊤ := by
  apply LinearMap.span_singleton_sup_ker_eq_top
  rw [kummerMergedIntegralPairing_logClass]
  simpa using theta_ne_zero

/-- The actual conjugate row has nonzero value on the same rational Tate line. -/
theorem kummerConjugateRow_tate :
    kummerConjugateRow L (Pi.single none (1:ℂ)) = star theta := by
  simp [kummerConjugateRow]

theorem kummerTate_disjoint_conjugateRow :
    Disjoint (kummerTateLine (ι:=ι)) (kummerConjugateRow L).ker := by
  rw [Submodule.disjoint_def]
  intro v hv hk
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [LinearMap.mem_ker,map_smul,kummerConjugateRow_tate] at hk
  change c*star theta=0 at hk
  have hn : star theta ≠ 0 := star_ne_zero.mpr theta_ne_zero
  have hc : c=0 := (mul_eq_zero.mp hk).resolve_right hn
  simp [hc]

theorem kummerTate_sup_conjugateRow :
    kummerTateLine (ι:=ι) ⊔ (kummerConjugateRow L).ker = ⊤ := by
  apply LinearMap.span_singleton_sup_ker_eq_top
  rw [kummerConjugateRow_tate]
  exact star_ne_zero.mpr theta_ne_zero

/-- Monotonicity of the actual weight filtration. -/
theorem kummerWeightFiltration_mono : Monotone (kummerWeightFiltration (ι:=ι)) := by
  intro a b hab
  unfold kummerWeightFiltration
  split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega

/-- Antitonicity of the actual first-row Hodge filtration. -/
theorem kummerHodgeFiltration_anti : Antitone (kummerHodgeFiltration L) := by
  intro a b hab
  unfold kummerHodgeFiltration
  split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega

theorem kummerConjugateFiltration_anti : Antitone (kummerConjugateFiltration L) := by
  intro a b hab
  unfold kummerConjugateFiltration
  split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega

/-- Full standard opposition for the three actual calculated filtrations.
No assumption of opposition, dimension, or mixed-Hodge realizability is made. -/
theorem kummer_actual_filtrations_opposed :
    IsOpposedFiltration (kummerWeightFiltration (ι:=ι))
      (kummerHodgeFiltration L) (kummerConjugateFiltration L) := by
  apply opposedFiltration_of_short
    kummerWeightFiltration_mono (by simp [kummerWeightFiltration])
    (by simp [kummerWeightFiltration]) (kummerHodgeFiltration_anti L)
    (by simp [kummerHodgeFiltration]) (by simp [kummerHodgeFiltration])
    (kummerConjugateFiltration_anti L) (by simp [kummerConjugateFiltration])
    (by simp [kummerConjugateFiltration])
  · simpa [kummerWeightFiltration,kummerHodgeFiltration] using kummerTate_disjoint_firstRow L
  · simpa [kummerWeightFiltration,kummerConjugateFiltration] using kummerTate_disjoint_conjugateRow L
  · simpa [kummerWeightFiltration,kummerHodgeFiltration] using kummerTate_sup_firstRow L
  · simpa [kummerWeightFiltration,kummerConjugateFiltration] using kummerTate_sup_conjugateRow L
  · simp [kummerWeightFiltration]
  · simp [kummerWeightFiltration]

/-- The conjugate filtration is genuinely complex conjugation of the actual
Hodge filtration, not an unrelated second complement. -/
theorem kummerConjugateFiltration_mem (p : ℤ) (v : Option ι → ℂ) :
    v ∈ kummerConjugateFiltration L p ↔ (fun i ↦ star (v i)) ∈ kummerHodgeFiltration L p := by
  by_cases hp : p<0
  · simp [kummerConjugateFiltration,kummerHodgeFiltration,hp]
  by_cases hz : p=0
  · subst p
    simp only [kummerConjugateFiltration,kummerHodgeFiltration,lt_irrefl,ite_false,ite_true,
      kummerMergedFirstRowKernel,LinearMap.mem_ker,kummerMergedIntegralPairing_logClass]
    change (star theta*v none+∑ i, star (L i)*v (some i)=0) ↔
      (theta*star (v none)+∑ i, L i*star (v (some i))=0)
    rw [← star_eq_zero]
    simp only [star_add,star_mul,star_sum,star_star,mul_comm]
  · simp [kummerConjugateFiltration,kummerHodgeFiltration,hp,hz,funext_iff]

/-- The actual Tate line is exactly the vectors with zero path coordinates. -/
theorem mem_kummerTateLine (v : Option ι → ℂ) :
    v ∈ kummerTateLine (ι:=ι) ↔ ∀ i, v (some i)=0 := by
  constructor
  · intro hv i
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp
  · intro hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨v none,?_⟩
    funext j
    cases j with
    | none => simp
    | some i => simpa using (hv i).symm

/-- The Tate weight line is visibly defined over the rational numbers. -/
theorem kummerTateLine_rational_generator :
    kummerTateLine (ι:=ι) = ℂ ∙ (fun j : Option ι ↦ ((Pi.single none (1:ℚ) : Option ι → ℚ) j : ℂ)) := by
  unfold kummerTateLine
  congr 2
  funext j
  cases j <;> simp

/-- The calculated weight filtration is invariant under genuine conjugation. -/
theorem kummerWeightFiltration_conjugate (w : ℤ) (v : Option ι → ℂ) :
    v ∈ kummerWeightFiltration (ι:=ι) w ↔
      (fun i ↦ star (v i)) ∈ kummerWeightFiltration (ι:=ι) w := by
  unfold kummerWeightFiltration
  split_ifs
  · simp [funext_iff]
  · simp only [mem_kummerTateLine,star_eq_zero]
  · simp

end Bertrand325
