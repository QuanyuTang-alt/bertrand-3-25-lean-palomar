module

public import Bertrand325.CohomologyReadout
public import Bertrand325.KummerPointComparison
public import Bertrand325.AnalyticPeriodChart
public import Bertrand325.EllipticLevelAnalyticChart
public import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex

@[expose] public noncomputable section

namespace Bertrand325

open Matrix
open scoped UpperHalfPlane Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds MarkedSystems

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ellipticBlockIndex : {n : ℕ} → Fin n → Fin 2 → ellipticKummerSumIndex ι n
  | 0, i, _ => i.elim0
  | _ + 1, i, j => Fin.cases (.inl j) (fun k => .inr (ellipticBlockIndex k j)) i

def kummerBlockIndex : (n : ℕ) → Option ι → ellipticKummerSumIndex ι n
  | 0, i => i
  | _ + 1, i => .inr (kummerBlockIndex _ i)

theorem ellipticKummerBlockHom_elliptic {n : ℕ}
    (E : Fin n → GL (Fin 2) ℂ) (K : GL (Option ι) ℂ)
    (i : Fin n) (j k : Fin 2) :
    (ellipticKummerBlockHom n (E, K)).val (ellipticBlockIndex i j) (ellipticBlockIndex i k) =
      (E i).val j k := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact ih (E ∘ Fin.succ) i

theorem ellipticKummerBlockHom_kummer (n : ℕ)
    (E : Fin n → GL (Fin 2) ℂ) (K : GL (Option ι) ℂ) (j k : Option ι) :
    (ellipticKummerBlockHom n (E, K)).val (kummerBlockIndex n j) (kummerBlockIndex n k) =
      K.val j k := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (E ∘ Fin.succ)

variable {H : Hall}

/-- Sum the untwisted elliptic cohomologies with a single common Kummer
cohomology block, keeping the same indexing as the homological proof. -/
def jointCohomologyData : {n : ℕ} → (Fin n → CohomologyFrameData H (Fin 2)) →
    CohomologyFrameData H (Option ι) → CohomologyFrameData H (ellipticKummerSumIndex ι n)
  | 0, _, K => K
  | _ + 1, E, K => (E 0).sum (jointCohomologyData (E ∘ Fin.succ) K)

theorem jointCohomologyData_isGeometric {n : ℕ}
    (E : Fin n → CohomologyFrameData H (Fin 2)) (K : CohomologyFrameData H (Option ι))
    (hE : ∀ i, UnitGeometricCoframe comparisonDyadicPrime H (E i))
    (hK : UnitGeometricCoframe comparisonDyadicPrime H K) :
    UnitGeometricCoframe comparisonDyadicPrime H (jointCohomologyData E K) := by
  induction n with
  | zero => exact hK
  | succ n ih => exact .sum (hE 0) (ih (E ∘ Fin.succ) (fun i => hE i.succ))

theorem jointCohomologyData_comparison {n : ℕ}
    (E : Fin n → CohomologyFrameData H (Fin 2)) (K : CohomologyFrameData H (Option ι)) (s : H.Mark) :
    (jointCohomologyData E K).comparison s =
      ellipticKummerBlockHom n ((fun i => (E i).comparison s), K.comparison s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change glSum ((E 0).comparison s, (jointCohomologyData (E ∘ Fin.succ) K).comparison s) = _
    rw [ih]
    rfl

theorem jointCohomologyData_hodge {n : ℕ} (E : Fin n → CohomologyFrameData H (Fin 2))
    (L : ι → ℂ) (s : H.Mark) (τ : Fin n → ℍ)
    (h : ∀ i, (E i).fiber s = (ellipticComputedMHS (τ i)).dual) :
    (jointCohomologyData E (kummerCohomologyData H L)).fiber s = (ellipticKummerSumMHS τ L).dual := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((E 0).fiber s).sum ((jointCohomologyData (E ∘ Fin.succ) _).fiber s) = _
    have hrest := ih (E ∘ Fin.succ) (τ ∘ Fin.succ) (fun i => h i.succ)
    rw [h 0, hrest, ellipticKummerSumMHS]
    apply MHS.action_injective
    apply MonoidHom.ext
    intro t
    rw [MHS.sum_action, MHS.dual_action, MHS.dual_action, MHS.dual_action,
      MHS.sum_action, glDual_glSum]

end Bertrand325
