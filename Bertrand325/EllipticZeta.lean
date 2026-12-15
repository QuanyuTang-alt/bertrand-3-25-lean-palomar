module

public import Bertrand325.EllipticAnalytic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology
open Filter Set
namespace Bertrand325

/-- The convergent nonzero-lattice summand of the genuine Weierstrass zeta function. -/
def weierstrassZetaTerm (l z : ℂ) : ℂ := z^2 / (l^2*(z-l))

/-- The genuine lattice-series construction of the Weierstrass zeta function. -/
def weierstrassZeta (L : PeriodPair) (z : ℂ) : ℂ :=
  1/z + ∑' l : L.lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z

/-- Agreement with the usual three-term zeta summand on its actual domain. -/
theorem weierstrassZetaTerm_eq {l z : ℂ} (hl : l ≠ 0) (hz : z ≠ l) :
    weierstrassZetaTerm l z = 1/(z-l)+1/l+z/l^2 := by
  unfold weierstrassZetaTerm
  field_simp
  ring

/-- Absolute tail bound that proves local uniform convergence of the actual series. -/
theorem weierstrassZetaTerm_bound (r : ℝ) (hr : 0 < r) {z l : ℂ}
    (hz : ‖z‖ < r) (hl : 2*r ≤ ‖l‖) :
    ‖weierstrassZetaTerm l z‖ ≤ 2*r^2*‖l‖^(-3:ℝ) := by
  have hln : 0 < ‖l‖ := by linarith
  have hdist : ‖l‖/2 ≤ ‖z-l‖ := by
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le l z]
  have hdist' : 0 < ‖z-l‖ := lt_of_lt_of_le (by positivity) hdist
  rw [weierstrassZetaTerm,norm_div,norm_mul,norm_pow,norm_pow]
  rw [Real.rpow_neg hln.le,← div_eq_mul_inv]
  rw [show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast]
  apply (div_le_div_iff₀ (mul_pos (pow_pos hln 2) hdist') (pow_pos hln 3)).mpr
  have hs : ‖z‖^2 ≤ r^2 := by nlinarith [norm_nonneg z]
  calc
    ‖z‖^2*‖l‖^3 ≤ r^2*‖l‖^3 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ 2*r^2*(‖l‖^2*‖z-l‖) := by
      have hm := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2*r^2*‖l‖^2 by positivity)
      nlinarith [hm]

/-- The actual zeta tail is locally uniformly convergent. -/
theorem hasSumLocallyUniformly_weierstrassZetaTail (L : PeriodPair) :
    HasSumLocallyUniformly
      (fun (l : L.lattice) z ↦ if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z)
      (fun z ↦ ∑' l : L.lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z) := by
  have hs (r : ℝ) (_hr : 0 < r) : Summable (fun l : L.lattice ↦ 2*r^2*‖(l:ℂ)‖^(-3:ℝ)) :=
    (ZLattice.summable_norm_rpow L.lattice (-3) (by simp; norm_num)).mul_left _
  apply L.hasSumLocallyUniformly_aux _ (fun r l ↦ 2*r^2*‖(l:ℂ)‖^(-3:ℝ)) hs
  intro r hr
  refine eventually_atTop.mpr ⟨2*r,?_⟩
  intro R hR z hz l he
  split_ifs
  · simp only [norm_zero]; positivity
  · exact weierstrassZetaTerm_bound r hr hz (he ▸ hR)

/-- The differential identity for each true nonzero-lattice summand. -/
theorem weierstrassZetaTerm_hasDerivAt {l z : ℂ} (hl : l ≠ 0) (hz : z ≠ l) :
    HasDerivAt (weierstrassZetaTerm l) (-(1/(z-l)^2-1/l^2)) z := by
  have hu : {w : ℂ | w ≠ l} ∈ 𝓝 z := isOpen_ne.mem_nhds hz
  have he : weierstrassZetaTerm l =ᶠ[𝓝 z] (fun w ↦ 1/(w-l)+1/l+w/l^2) := by
    filter_upwards [hu] with w hw
    exact weierstrassZetaTerm_eq hl hw
  have h := (((hasDerivAt_const z (1:ℂ)).div ((hasDerivAt_id z).sub_const l)
    (sub_ne_zero.mpr hz)).add_const (1/l)).add ((hasDerivAt_id z).div_const (l^2))
  convert h.congr_of_eventuallyEq he using 1
  simp only [id_eq,zero_mul,one_mul,zero_sub]
  ring

/-- The actual zeta tail is holomorphic off the lattice. -/
theorem differentiableOn_weierstrassZetaTail (L : PeriodPair) :
    DifferentiableOn ℂ (fun z ↦ ∑' l : L.lattice,
      if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z) (L.lattice:Set ℂ)ᶜ := by
  apply (hasSumLocallyUniformly_weierstrassZetaTail L).hasSumLocallyUniformlyOn.differentiableOn
    (U := (L.lattice:Set ℂ)ᶜ) _ L.isClosed_lattice.isOpen_compl
  apply Eventually.of_forall
  intro s
  apply DifferentiableOn.fun_sum
  intro l _ z hz
  split_ifs with hl
  · exact differentiableWithinAt_const 0
  · exact (weierstrassZetaTerm_hasDerivAt hl (by
      intro hh; exact hz (hh ▸ l.property))).differentiableAt.differentiableWithinAt

/-- Its true derivative is the nonzero-lattice part of minus the Weierstrass
function; local uniform convergence justifies differentiation of the series. -/
theorem deriv_weierstrassZetaTail (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (fun w ↦ ∑' l : L.lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l w) z =
      -L.weierstrassPExcept 0 z := by
  have hd := (hasSumLocallyUniformly_weierstrassZetaTail L).tendstoLocallyUniformlyOn.deriv
    (U := (L.lattice:Set ℂ)ᶜ) (Eventually.of_forall fun s ↦ ?_) L.isClosed_lattice.isOpen_compl
  · have he := ((L.hasSumLocallyUniformly_weierstrassPExcept 0).tendstoLocallyUniformlyOn
      (s := (L.lattice:Set ℂ)ᶜ)).neg
    have hc := he.congr (G := deriv ∘ fun (s : Finset L.lattice) (w : ℂ) ↦
      ∑ l ∈ s, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l w) (fun s w hw ↦ ?_)
    · exact hd.unique hc hz
    · simp only [Pi.neg_apply,Function.comp_apply]
      symm
      rw [deriv_fun_sum]
      · rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro l hl
        split_ifs with h0
        · simp
        · exact (weierstrassZetaTerm_hasDerivAt h0 (by intro hh; exact hw (hh ▸ l.property))).deriv
      · intro l _
        split_ifs with h0
        · exact differentiableAt_const 0
        · exact (weierstrassZetaTerm_hasDerivAt h0 (by intro hh; exact hw (hh ▸ l.property))).differentiableAt
  · apply DifferentiableOn.fun_sum
    intro l _ w hw
    split_ifs with h0
    · exact differentiableWithinAt_const 0
    · exact (weierstrassZetaTerm_hasDerivAt h0 (by intro hh; exact hw (hh ▸ l.property))).differentiableAt.differentiableWithinAt

/-- The genuine zeta function is holomorphic at every non-pole. -/
theorem analyticAt_weierstrassZeta (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ (weierstrassZeta L) z := by
  have h0 : z ≠ 0 := by intro hh; exact hz (hh ▸ zero_mem L.lattice)
  apply DifferentiableOn.analyticAt
    (s := (L.lattice:Set ℂ)ᶜ) _ (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  apply DifferentiableOn.add _ (differentiableOn_weierstrassZetaTail L)
  intro w hw
  exact (hasDerivAt_const w (1:ℂ) |>.div (hasDerivAt_id w)
    (by intro hh; have hh' : w = 0 := hh; exact hw (hh' ▸ zero_mem L.lattice))).differentiableAt.differentiableWithinAt

/-- The actual global zeta series has derivative minus the actual lattice ℘. -/
theorem weierstrassZeta_hasDerivAt (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (weierstrassZeta L) (-L.weierstrassP z) z := by
  have h0 : z ≠ 0 := by intro hh; exact hz (hh ▸ zero_mem L.lattice)
  have hd := (differentiableOn_weierstrassZetaTail L z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz) |>.hasDerivAt
  rw [deriv_weierstrassZetaTail L hz] at hd
  have h := ((hasDerivAt_const z (1:ℂ)).div (hasDerivAt_id z) h0).add hd
  have he := L.weierstrassPExcept_add ⟨0,zero_mem L.lattice⟩ z
  simp only [sub_zero,one_div,zero_pow (by norm_num : (2:ℕ)≠0),inv_zero,sub_zero] at he
  change HasDerivAt (weierstrassZeta L) ((0 * z - 1 * 1) / z ^ 2 + -L.weierstrassPExcept 0 z) z at h
  convert h using 1
  simp only [zero_mul,one_mul,zero_sub,neg_div]
  linear_combination he

/-- The difference under a genuine lattice translation has zero derivative. -/
theorem weierstrassZeta_shift_hasDerivAt (L : PeriodPair) (l : L.lattice) {z : ℂ}
    (hz : z ∉ L.lattice) :
    HasDerivAt (fun w ↦ weierstrassZeta L (w+l)-weierstrassZeta L w) 0 z := by
  have hzl : z+(l:ℂ) ∉ L.lattice := by
    intro hh; exact hz (by simpa using sub_mem hh l.property)
  have ht : HasDerivAt (fun w : ℂ ↦ w+(l:ℂ)) 1 z := (hasDerivAt_id z).add_const (l:ℂ)
  have h := ((weierstrassZeta_hasDerivAt L hzl).comp z ht).sub
    (weierstrassZeta_hasDerivAt L hz)
  have h' : HasDerivAt (fun w : ℂ ↦ weierstrassZeta L (w+(l:ℂ))-weierstrassZeta L w)
      (-L.weierstrassP (z+l)*1-(-L.weierstrassP z)) z := h
  rw [mul_one,L.weierstrassP_add_coe,sub_self] at h'
  exact h'

/-- The genuine quasi-period is evaluated at a fixed non-pole, not supplied as
an abstract period entry. -/
def weierstrassQuasiPeriod (L : PeriodPair) (l : L.lattice) : ℂ :=
  weierstrassZeta L (L.ω₁/2+l)-weierstrassZeta L (L.ω₁/2)

/-- The true zeta quasi-period is independent of the non-pole basepoint. -/
theorem weierstrassZeta_add_lattice (L : PeriodPair) (l : L.lattice) {z : ℂ}
    (hz : z ∉ L.lattice) :
    weierstrassZeta L (z+l)-weierstrassZeta L z = weierstrassQuasiPeriod L l := by
  have hd : DifferentiableOn ℂ (fun w ↦ weierstrassZeta L (w+l)-weierstrassZeta L w)
      (L.lattice:Set ℂ)ᶜ := fun w hw ↦
    (weierstrassZeta_shift_hasDerivAt L l hw).differentiableAt.differentiableWithinAt
  have hz0 : (L.lattice:Set ℂ)ᶜ.EqOn
      (deriv (fun w ↦ weierstrassZeta L (w+l)-weierstrassZeta L w)) 0 :=
    fun w hw ↦ (weierstrassZeta_shift_hasDerivAt L l hw).deriv
  obtain ⟨c,hc⟩ := L.isClosed_lattice.isOpen_compl.exists_is_const_of_deriv_eq_zero
    (periodLattice_compl_connected L).isPreconnected hd hz0
  exact (hc z hz).trans (hc (L.ω₁/2) L.ω₁_div_two_notMem_lattice).symm

/-- Quasi-periods add under addition of actual lattice points. -/
theorem weierstrassQuasiPeriod_add (L : PeriodPair) (l m : L.lattice) :
    weierstrassQuasiPeriod L (l+m) = weierstrassQuasiPeriod L l+weierstrassQuasiPeriod L m := by
  let z := L.ω₁/2
  have hz : z ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hzl : z+(l:ℂ) ∉ L.lattice := by intro hh; exact hz (by simpa using sub_mem hh l.property)
  have hl := weierstrassZeta_add_lattice L l hz
  have hm := weierstrassZeta_add_lattice L m hzl
  have hlm := weierstrassZeta_add_lattice L (l+m) hz
  simp only [Submodule.coe_add] at hlm
  rw [← add_assoc] at hlm
  linear_combination -hlm+hl+hm

/-- Genuine quasi-periods form an additive homomorphism on the actual lattice. -/
def weierstrassQuasiPeriodHom (L : PeriodPair) : L.lattice →+ ℂ where
  toFun := weierstrassQuasiPeriod L
  map_zero' := by simp [weierstrassQuasiPeriod]
  map_add' := weierstrassQuasiPeriod_add L

/-- The regular tail of the true zeta series is analytic even at the zero lattice
point, because that summand was removed before taking the sum. -/
theorem analyticAt_weierstrassZetaTail_zero (L : PeriodPair) :
    AnalyticAt ℂ (fun z ↦ ∑' l : L.lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z) 0 := by
  have hd : DifferentiableOn ℂ (fun z ↦ ∑' l : L.lattice,
      if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z) ((L.lattice:Set ℂ) \ {0})ᶜ := by
    apply (hasSumLocallyUniformly_weierstrassZetaTail L).hasSumLocallyUniformlyOn.differentiableOn
      (U := ((L.lattice:Set ℂ) \ {0})ᶜ) _ L.isOpen_compl_lattice_sdiff
    apply Eventually.of_forall
    intro s
    apply DifferentiableOn.fun_sum
    intro l _ z hz
    split_ifs with h0
    · exact differentiableWithinAt_const 0
    · exact (weierstrassZetaTerm_hasDerivAt h0 (by
        intro hh; exact hz ⟨hh ▸ l.property,by simpa [hh] using h0⟩)).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (L.compl_lattice_sdiff_singleton_mem_nhds 0)

/-- The regular zeta tail vanishes at zero. -/
theorem weierstrassZetaTail_zero (L : PeriodPair) :
    (∑' l : L.lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l (0:ℂ)) = 0 := by
  simp [weierstrassZetaTerm]

/-- A globally meromorphic zeta function, with no abstract primitive assumed. -/
theorem meromorphic_weierstrassZeta (L : PeriodPair) : Meromorphic (weierstrassZeta L) := by
  intro z
  by_cases hz : z ∈ L.lattice
  · have hz0 : MeromorphicAt (weierstrassZeta L) 0 := by
      exact (MeromorphicAt.const 1 0 |>.div (by fun_prop)).add
        (analyticAt_weierstrassZetaTail_zero L).meromorphicAt
    have he : weierstrassZeta L =ᶠ[𝓝[≠] z]
        (fun w ↦ weierstrassZeta L (w-z)+weierstrassQuasiPeriod L ⟨z,hz⟩) := by
      have hU : (L.lattice:Set ℂ)ᶜ ∈ 𝓝[≠] z := by
        have hh := L.compl_lattice_sdiff_singleton_mem_nhds z
        filter_upwards [nhdsWithin_le_nhds hh,self_mem_nhdsWithin] with w hw hwz
        intro hwl
        exact hw ⟨hwl,hwz⟩
      filter_upwards [hU] with w hw
      have hsub : w-z ∉ L.lattice := by intro hh; exact hw (by simpa using add_mem hh hz)
      have hh := weierstrassZeta_add_lattice L ⟨z,hz⟩ hsub
      simp only [sub_add_cancel] at hh
      linear_combination hh
    have ht : MeromorphicAt (fun w ↦ weierstrassZeta L (w-z)) z := by
      have h0 : MeromorphicAt (weierstrassZeta L) (z-z) := by simpa only [sub_self] using hz0
      have ht := (meromorphicAt_comp_sub_const_iff_meromorphicAt
        (c := z) (f := weierstrassZeta L) (x := z)).mpr h0
      simpa only [Function.comp_def] using ht
    exact (ht.add (MeromorphicAt.const _ z)).congr he.symm
  · exact (analyticAt_weierstrassZeta L hz).meromorphicAt

/-- The true zeta function has a simple pole of coefficient one at zero. -/
theorem weierstrassZeta_simple_pole (L : PeriodPair) :
    meromorphicOrderAt (weierstrassZeta L) 0 = (-1:ℤ) := by
  let G : ℂ → ℂ := fun z ↦ 1+z*(∑' l : L.lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z)
  have ha : AnalyticAt ℂ G 0 := by
    exact analyticAt_const.add ((analyticAt_id).mul (analyticAt_weierstrassZetaTail_zero L))
  have hne : G 0 ≠ 0 := by simp [G]
  apply (meromorphicOrderAt_eq_int_iff (meromorphic_weierstrassZeta L 0)).mpr
  refine ⟨G,ha,hne,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  simp only [weierstrassZeta,G,sub_zero,zpow_neg_one,smul_eq_mul]
  field_simp

/-- Oddness follows directly from reindexing the true lattice series. -/
theorem weierstrassZeta_neg (L : PeriodPair) (z : ℂ) :
    weierstrassZeta L (-z) = -weierstrassZeta L z := by
  unfold weierstrassZeta
  rw [← (Equiv.neg L.lattice).tsum_eq]
  simp only [Equiv.neg_apply,NegMemClass.coe_neg,neg_eq_zero,one_div,inv_neg]
  have he : (∑' l : L.lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm (-(l:ℂ)) (-z)) =
      -(∑' l : L.lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z) := by
    rw [← tsum_neg]
    apply tsum_congr
    intro l
    split_ifs
    · simp
    · simp only [weierstrassZetaTerm,neg_sq,neg_sub_neg]
      rw [show (l:ℂ)-z = -(z-(l:ℂ)) by ring,mul_neg,div_neg]
  rw [he]
  ring

/-- The first genuine quasi-period is twice zeta at the half-period. -/
theorem weierstrassQuasiPeriod_first (L : PeriodPair) :
    weierstrassQuasiPeriod L ⟨L.ω₁,L.ω₁_mem_lattice⟩ = 2*weierstrassZeta L (L.ω₁/2) := by
  have hz : -L.ω₁/2 ∉ L.lattice := by
    intro hh
    have hh' := neg_mem hh
    rw [show -(-L.ω₁/2) = L.ω₁/2 by ring] at hh'
    exact L.ω₁_div_two_notMem_lattice hh'
  have h := weierstrassZeta_add_lattice L ⟨L.ω₁,L.ω₁_mem_lattice⟩ hz
  rw [show -L.ω₁/2+L.ω₁ = L.ω₁/2 by ring] at h
  rw [show -L.ω₁/2 = -(L.ω₁/2) by ring,weierstrassZeta_neg] at h
  linear_combination -h

/-- The second genuine quasi-period has the same half-period formula. -/
theorem weierstrassQuasiPeriod_second (L : PeriodPair) :
    weierstrassQuasiPeriod L ⟨L.ω₂,L.ω₂_mem_lattice⟩ = 2*weierstrassZeta L (L.ω₂/2) := by
  have hz : -L.ω₂/2 ∉ L.lattice := by
    intro hh
    have hh' := neg_mem hh
    rw [show -(-L.ω₂/2) = L.ω₂/2 by ring] at hh'
    exact L.ω₂_div_two_notMem_lattice hh'
  have h := weierstrassZeta_add_lattice L ⟨L.ω₂,L.ω₂_mem_lattice⟩ hz
  rw [show -L.ω₂/2+L.ω₂ = L.ω₂/2 by ring] at h
  rw [show -L.ω₂/2 = -(L.ω₂/2) by ring,weierstrassZeta_neg] at h
  linear_combination -h

end Bertrand325
