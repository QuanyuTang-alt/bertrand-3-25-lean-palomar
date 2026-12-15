module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QuasiSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open Matrix PeriodPair Topology UpperHalfPlane OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- The quasi-periods of the positive ordered basis `(w τ, w)`. -/
def movingQuasiPeriods (τ : ℍ) (w : ℂ) : Fin 2 → ℂ :=
  ![(τ : ℂ) * (eta τ / w) - tatePeriod / w, eta τ / w]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
/-- Quasi-period normalization follows from the theta derivative on the
actual scaled lattice. -/
theorem movingQuasiPeriods_spec (τ : ℍ) {w : ℂ} (hw : w ≠ 0) :
    Quasis (scalePair (stdPair τ) w hw) (movingQuasiPeriods τ w) := by
  let D := scalePair (stdPair τ) w hw
  let hD := scalePair_scale (stdPair τ) w hw
  let Z (z : ℂ) := (L τ (z/w) + eta τ * (z/w)) / w
  have hz' {z : ℂ} (hz : z ∉ D.lattice) : z/w ∉ lat τ := by
    rw [← hD.mem, mul_comm w, div_mul_cancel₀ _ hw]
    exact hz
  have hZ : PrimitiveWP D Z := by
    intro z hz
    have h := hD.X (z/w)
    rw [mul_comm w,div_mul_cancel₀ _ hw] at h
    rw [h]
    have hd := (hasDerivAt_id' z).div_const w
    convert! ((((L_joint (hz' hz)).slice.differentiableAt.hasDerivAt.comp z hd).add
      (hd.const_mul (eta τ))).div_const w) using 1
    rw [← deriv_L_defect (hz' hz)]
    ring
  intro F hF z hz
  change PrimitiveWP D F at hF
  let V x := F x - Z x
  have hv (x : ℂ) (hx : x ∉ D.lattice) : HasDerivAt V 0 x := by
    have h := (hF x hx).sub (hZ x hx)
    rw [sub_self] at h
    exact h
  have hj (t : ℂ) (ht : t ∈ D.lattice) :
      F (z+t) - F z = Z (z+t) - Z z :=
    sub_eq_sub_iff_sub_eq_sub.mpr (D.isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
      (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
        (Set.countable_coe_iff.mp (inferInstance : Countable D.lattice))).2
      (fun x hx => (hv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hv x hx).deriv)
      ((add_mem_cancel_right ht).not.mpr hz) hz)
  constructor
  · rw [← sub_eq_iff_eq_add',hj _ D.ω₁_mem_lattice]
    change Z (z+w*(τ:ℂ))-Z z = (τ:ℂ)*(eta τ/w)-tatePeriod/w
    dsimp only [Z]
    rw [add_div z, mul_div_cancel_left₀ _ hw, L_tau (hz' hz)]
    ring
  · rw [← sub_eq_iff_eq_add',hj _ D.ω₂_mem_lattice]
    change Z (z+w*1)-Z z = eta τ/w
    dsimp only [Z]
    rw [add_div z,mul_div_cancel_left₀ _ hw,L_one (hz' hz)]
    ring

/-- The genuine period and quasi-period matrix varies continuously with a
continuous oriented period frame. -/
theorem continuous_movingQuasiTable {T : Type} [TopologicalSpace T]
    (τ : C(T, ℍ)) (w : C(T, ℂ)) (hw : ∀ t, w t ≠ 0) :
    Continuous (fun t => quasiTable (scalePair (stdPair (τ t)) (w t) (hw t))
      (movingQuasiPeriods (τ t) (w t))) := by
  have ht : Continuous (fun t => (τ t : ℂ)) := UpperHalfPlane.continuous_coe.comp τ.continuous
  have he : Continuous (fun t => eta (τ t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    change ContinuousAt (eta ∘ (fun x : T => (τ x : ℂ))) t
    exact ContinuousAt.comp (f := fun x : T => (τ x : ℂ))
      (ana_eta (τ t)).continuousAt ht.continuousAt
  have hq : Continuous (fun t => eta (τ t) / w t) := he.div w.continuous hw
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · change Continuous (fun t => w t * (τ t : ℂ))
    exact w.continuous.mul ht
  · change Continuous (fun t => w t * 1)
    exact w.continuous.mul continuous_const
  · change Continuous (fun t => (τ t : ℂ) * (eta (τ t) / w t) - tatePeriod / w t)
    exact (ht.mul hq).sub (continuous_const.div w.continuous hw)
  · change Continuous (fun t => eta (τ t) / w t)
    exact hq

end Bertrand325
