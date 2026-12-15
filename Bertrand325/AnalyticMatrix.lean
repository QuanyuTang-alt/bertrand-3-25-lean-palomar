module

public import Bertrand325.HodgeFrameTransport
public import Bertrand325.AnalyticPeriodChart
import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public noncomputable section

namespace Bertrand325

open Matrix
open OAI.NumberTheory.Transcendence.Groups

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem matrixFinTwo_eq_explicit (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = !![A 0 0, A 0 1; A 1 0, A 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Inverse-transpose of a holomorphic elliptic period matrix is holomorphic. -/
theorem analyticAt_glDual_finTwo (g : V → GL (Fin 2) ℂ) {x : V}
    (hg : AnalyticAt ℂ (fun y i j => (g y).val i j) x) :
    AnalyticAt ℂ (fun y i j => (glDual (g y)).val i j) x := by
  have h (i j : Fin 2) : AnalyticAt ℂ (fun y => (g y).val i j) x :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hg i) j
  let a (y : V) := (g y).val 0 0
  let b (y : V) := (g y).val 0 1
  let c (y : V) := (g y).val 1 0
  let d (y : V) := (g y).val 1 1
  let D (y : V) := a y * d y - b y * c y
  have hD (y : V) : D y = (g y).val.det := by
    rw [matrixFinTwo_eq_explicit (g y).val, Matrix.det_fin_two_of]
  have hDn : D x ≠ 0 := (hD x).trans_ne (g x).det_ne_zero
  have hDia : AnalyticAt ℂ (fun y => (D y)⁻¹) x :=
    (((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))).inv
      hDn
  have heq (y : V) :
      (glDual (g y)).val =
        !![(D y)⁻¹ * d y, (D y)⁻¹ * -c y; (D y)⁻¹ * -b y, (D y)⁻¹ * a y] := by
    rw [glDual_val, Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, ← hD,
      matrixFinTwo_eq_explicit (g y).val, Matrix.adjugate_fin_two_of, Ring.inverse_eq_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp_rw [heq]
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hDia.mul (h 1 1)
  · exact hDia.mul (h 1 0).neg
  · exact hDia.mul (h 0 1).neg
  · exact hDia.mul (h 0 0)

theorem analyticAt_glSum {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (E : V → GL n ℂ) (K : V → GL m ℂ) {x : V}
    (hE : AnalyticAt ℂ (fun y i j => (E y).val i j) x) (hK : AnalyticAt ℂ (fun y i j => (K y).val i j) x) :
    AnalyticAt ℂ (fun y i j => (glSum (E y, K y)).val i j) x := by
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  rcases i with i | i <;> rcases j with j | j
  · exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hE i) j
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hK i) j

end Bertrand325
