module

public import Bertrand325.PeriodLattice
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology
open Set Filter
namespace Bertrand325

/-- The complement of the actual lattice is connected, not an abstract connected
parameter domain supplied to later analytic arguments. -/
theorem periodLattice_compl_connected (L : PeriodPair) : IsConnected (L.lattice : Set ℂ)ᶜ := by
  have hs : (L.lattice : Set ℂ).Countable := countable_of_Lindelof_of_discrete (X := L.lattice)
  exact hs.isConnected_compl_of_one_lt_rank (by simp)

/-- A function equal to a constant on a punctured neighborhood has a meromorphic
order that cannot be a pole. Applied to `℘`, this excludes local constancy. -/
theorem weierstrass_not_eventually_constant_at_zero (L : PeriodPair) (c : ℂ) :
    ¬ L.weierstrassP =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ ↦ c) := by
  intro h
  have ho := meromorphicOrderAt_congr h
  rw [L.order_weierstrassP 0 (zero_mem L.lattice), meromorphicOrderAt_const] at ho
  split_ifs at ho <;> norm_num at ho

/-- The derivative cannot vanish on the whole complement of the lattice. -/
theorem weierstrass_deriv_not_zero_on_compl (L : PeriodPair) :
    ¬ (L.lattice : Set ℂ)ᶜ.EqOn L.derivWeierstrassP 0 := by
  intro h
  have hd : (L.lattice : Set ℂ)ᶜ.EqOn (deriv L.weierstrassP) 0 := by
    rw [L.deriv_weierstrassP]
    exact h
  obtain ⟨c,hc⟩ := L.isClosed_lattice.isOpen_compl.exists_is_const_of_deriv_eq_zero
    (periodLattice_compl_connected L).isPreconnected L.differentiableOn_weierstrassP hd
  apply weierstrass_not_eventually_constant_at_zero L c
  have hu : (L.lattice : Set ℂ)ᶜ ∈ 𝓝[≠] (0 : ℂ) := by
    have h₀ := L.compl_lattice_sdiff_singleton_mem_nhds 0
    have h₀' : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝[≠] (0 : ℂ) := nhdsWithin_le_nhds h₀
    filter_upwards [h₀', self_mem_nhdsWithin] with z hz hz'
    have hz' : z ≠ 0 := hz'
    intro hzL
    exact hz ⟨hzL,hz'⟩
  filter_upwards [hu] with z hz
  exact hc z hz

/-- At every non-pole the derivative is nonzero arbitrarily nearby. This is
sufficient to cancel the derivative in analytic identities and then extend by continuity. -/
theorem weierstrass_deriv_frequently_ne_zero (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    ∃ᶠ w in 𝓝 z, L.derivWeierstrassP w ≠ 0 := by
  by_contra hh
  rw [not_frequently] at hh
  have hzero : L.derivWeierstrassP =ᶠ[𝓝 z] (fun _ ↦ (0 : ℂ)) := hh.mono fun w hw ↦ not_ne_iff.mp hw
  have he := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (periodLattice_compl_connected L).isPreconnected hz hzero
  exact weierstrass_deriv_not_zero_on_compl L he

/-- Differentiating the genuine elliptic equation produces the second derivative
identity where the first derivative is nonzero. -/
theorem weierstrass_second_deriv_of_ne_zero (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) (hD : L.derivWeierstrassP z ≠ 0) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have hopen := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have heq : (fun w ↦ L.derivWeierstrassP w ^ 2) =ᶠ[𝓝 z]
      (fun w ↦ 4*L.weierstrassP w^3-L.g₂*L.weierstrassP w-L.g₃) := by
    filter_upwards [hopen] with w hw
    exact L.derivWeierstrassP_sq w hw
  have hP := (L.differentiableOn_weierstrassP z hz).differentiableAt hopen
  have hD' := (L.differentiableOn_derivWeierstrassP z hz).differentiableAt hopen
  have hP' : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
    simpa only [L.deriv_weierstrassP] using hP.hasDerivAt
  have h1 := hD'.hasDerivAt.pow 2
  have h2 := (((hP'.pow 3).const_mul 4).sub (hP'.const_mul L.g₂)).sub_const L.g₃
  have h1' : HasDerivAt (fun w ↦ L.derivWeierstrassP w^2)
      (2*L.derivWeierstrassP z * deriv L.derivWeierstrassP z) z := by
    change HasDerivAt (fun w ↦ L.derivWeierstrassP w^2) _ z at h1
    simpa using h1
  have h2' : HasDerivAt (fun w ↦ 4*L.weierstrassP w^3-L.g₂*L.weierstrassP w-L.g₃)
      (12*L.weierstrassP z^2*L.derivWeierstrassP z-L.g₂*L.derivWeierstrassP z) z := by
    change HasDerivAt (fun w ↦ 4*L.weierstrassP w^3-L.g₂*L.weierstrassP w-L.g₃) _ z at h2
    convert h2 using 1
    norm_num
    ring
  have he := h1'.unique (h2'.congr_of_eventuallyEq heq)
  have hm : L.derivWeierstrassP z * (2*deriv L.derivWeierstrassP z) =
      L.derivWeierstrassP z * (12*L.weierstrassP z^2-L.g₂) := by linear_combination he
  have hc := (mul_left_cancel₀ hD) hm
  linear_combination (1/2 : ℂ)*hc

/-- The genuine second derivative formula also holds at branch points by continuity. -/
theorem weierstrass_second_deriv (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have hA := L.analyticOnNhd_derivWeierstrassP z hz
  have hc : ContinuousAt (deriv L.derivWeierstrassP) z := hA.deriv.continuousAt
  have hP := (L.analyticOnNhd_weierstrassP z hz).continuousAt
  have he := weierstrass_deriv_frequently_ne_zero L hz
  have hU : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have hEq : ∃ᶠ w in 𝓝 z, deriv L.derivWeierstrassP w = 6*L.weierstrassP w^2-L.g₂/2 :=
    (he.and_eventually hU).mono fun w hw ↦ weierstrass_second_deriv_of_ne_zero L hw.2 hw.1
  have hc' : ContinuousAt (fun w ↦ 6*L.weierstrassP w^2-L.g₂/2) z := by fun_prop
  exact tendsto_nhds_unique_of_frequently_eq hc hc' hEq

end Bertrand325
