module

public import Bertrand325.MarkedPeriodSection
public import Bertrand325.ComparisonChartProjection
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Filter MvPolynomial
open scoped UpperHalfPlane Topology

/-- The marked lattices of the factors give a chart over a neighborhood
of the corresponding point of the product Weierstrass parameter space. -/
theorem exists_markedPeriodProduct {κ : Type} [Finite κ] (τ : κ → ℍ) :
    let b (i : κ) := ((nomePeriodPair (τ i)).g₂, (nomePeriodPair (τ i)).g₃)
    ∃ U : Set (κ → ℂ × ℂ), IsOpen U ∧ ∃ hb : b ∈ U, ∃ Q : U → κ → PeriodPair,
      (∀ (x : U) i, ((Q x i).g₂, (Q x i).g₃) = x.1 i) ∧
      (∀ i, Q ⟨b, hb⟩ i = nomePeriodPair (τ i)) ∧
      Continuous (fun x i => ((Q x i).ω₁, (Q x i).ω₂)) := by
  dsimp only
  choose U hU hb Q hbase hcenter hcont using fun i => exists_markedPeriodSection (τ i)
  let V : Set (κ → ℂ × ℂ) := Set.pi Set.univ U
  have hbV : (fun i => ((nomePeriodPair (τ i)).g₂, (nomePeriodPair (τ i)).g₃)) ∈ V :=
    fun i _ => hb i
  let proj (i : κ) (x : V) : U i := ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
  refine ⟨V, isOpen_set_pi Set.finite_univ (fun i _ => hU i), hbV,
    (fun x i => Q i (proj i x)), ?_, ?_, ?_⟩
  · exact fun x i => hbase i (proj i x)
  · exact hcenter
  · exact continuous_pi fun i => (hcont i).comp
      (Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val)
        (fun x : V => x.2 i (Set.mem_univ i)))

/-- The two rational equations per factor isolate the normalized point on
any of these restricted comparison graphs. -/
theorem markedPeriodProduct_isolation {ι κ : Type} [Fintype ι]
    (L : ι → ℂ) (τ : κ → ℍ) (coeff : κ → Option ι → ℚ)
    (hcoeff : ∀ i, ∑ j, (coeff i j : ℂ) * Option.elim' theta L j = theta * (τ i : ℂ))
    {U : Type} (Q : U → κ → PeriodPair) :
    let p := ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i))
    (∀ e, aeval p (ellipticPeriodEquations coeff e) = 0) ∧
      ∀ w ∈ Set.range (fun x => ellipticPeriodGraphPoint L (Q x)),
        (∀ e, aeval w (ellipticPeriodEquations coeff e) = 0) → w = p := by
  dsimp only
  have h := ellipticPeriodGraphPoint_eq_of_equations L τ coeff hcoeff
  refine ⟨(h _).mpr rfl, ?_⟩
  rintro _ ⟨x, rfl⟩ hz
  exact congrArg (ellipticPeriodGraphPoint L) ((h (Q x)).mp hz)

end Bertrand325
