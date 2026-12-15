module

public import Bertrand325.CohomologyPeriodBlocks
public import Bertrand325.AnalyticMatrix
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public noncomputable section

namespace Bertrand325

open Matrix
open OAI.NumberTheory.Transcendence.Groups

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem analyticAt_ellipticKummerBlock {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (E : V → Fin n → GL (Fin 2) ℂ) (K : V → GL (Option ι) ℂ) {x : V}
    (hE : ∀ i, AnalyticAt ℂ (fun y j k => (E y i).val j k) x)
    (hK : AnalyticAt ℂ (fun y i j => (K y).val i j) x) :
    AnalyticAt ℂ (fun y i j => (ellipticKummerBlockHom n (E y, K y)).val i j) x := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    exact analyticAt_glSum (fun y => E y 0)
      (fun y => ellipticKummerBlockHom n (E y ∘ Fin.succ, K y))
      (hE 0) (ih (fun y => E y ∘ Fin.succ) (fun i => hE i.succ))

end Bertrand325
