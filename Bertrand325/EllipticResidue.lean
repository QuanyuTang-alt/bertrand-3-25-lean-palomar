module

public import Bertrand325.EllipticZeta
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology
open Set Filter
namespace Bertrand325

/-- The actual zeta series has residue one at zero: its integral on every
sufficiently small positively oriented circle is the actual Tate period. -/
theorem weierstrassZeta_circle_integral (L : PeriodPair) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      (∮ z in C(0,r), weierstrassZeta L z) = theta := by
  let F : ℂ → ℂ := fun z ↦ ∑' l : L.lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z
  have ha : AnalyticAt ℂ F 0 := analyticAt_weierstrassZetaTail_zero L
  obtain ⟨R,hR,hA⟩ := ha.exists_ball_analyticOnNhd
  refine ⟨R,hR,fun r hr hrR ↦ ?_⟩
  have hc : ContinuousOn F (Metric.closedBall 0 r) := fun z hz ↦
    (hA z (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hrR))).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℂ F (Metric.ball 0 r) := fun z hz ↦
    (hA z (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans hrR))).differentiableAt.differentiableWithinAt
  have hzero : (∮ z in C(0,r), F z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty hc
      (fun z hz ↦ (hA z (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz.1).trans hrR))).differentiableAt)
  have hfi : CircleIntegrable F 0 r := (hc.mono Metric.sphere_subset_closedBall).circleIntegrable hr.le
  have hi : CircleIntegrable (fun z : ℂ ↦ 1/z) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact continuousOn_const.div continuousOn_id (fun z hz ↦ by
      intro hh
      subst z
      have hh' : (0:ℝ) = r := by simpa using hz
      linarith)
  unfold weierstrassZeta
  rw [circleIntegral.integral_add hi hfi,hzero,add_zero]
  have he : (fun z : ℂ ↦ 1/z) = (fun z : ℂ ↦ (z-0)⁻¹) := by funext z; simp
  rw [he,circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hr)]
  rfl

end Bertrand325
