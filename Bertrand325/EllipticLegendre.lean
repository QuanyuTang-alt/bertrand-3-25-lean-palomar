module

public import Bertrand325.ParallelogramIntegral
public import Bertrand325.EllipticZeta
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology Interval
open Set Filter MeasureTheory
namespace Bertrand325

/-- A negative-real-axis branch identity on the upper half-plane, including the
exact jump used to calculate the boundary integral around the origin. -/
theorem complex_log_neg_upper {z : ℂ} (hz : 0 < z.im) :
    Complex.log (-z) = Complex.log z-(Real.pi:ℂ)*Complex.I := by
  rw [Complex.log,Complex.log, norm_neg,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
  push_cast
  ring

/-- Complex logarithm differentiates along a line disjoint from the real axis. -/
theorem complex_log_line_hasDerivAt (z w : ℂ) (t : ℝ)
    (h : (z+(t:ℂ)*w).im ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Complex.log (z+(s:ℂ)*w)) (w/(z+(t:ℂ)*w)) t := by
  have hs : z+(t:ℂ)*w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inr h
  have hd : HasDerivAt (fun s : ℂ ↦ z+s*w) w (t:ℂ) := by
    simpa using (hasDerivAt_id (t:ℂ)).mul_const w |>.const_add z
  have hc := ((Complex.hasDerivAt_log hs).comp (t:ℂ) hd).comp_ofReal
  have hc' : HasDerivAt (fun s : ℝ ↦ Complex.log (z+(s:ℂ)*w))
      ((z+(t:ℂ)*w)⁻¹*w) t := hc
  simpa only [div_eq_mul_inv,mul_comm] using hc'

/-- Integration of the actual inverse differential along any line whose
imaginary part does not vanish on the integration interval. -/
theorem complex_inverse_line_integral (z w : ℂ) (a b : ℝ)
    (h : ∀ t ∈ [[a,b]], (z+(t:ℂ)*w).im ≠ 0) :
    (∫ t : ℝ in a..b, w/(z+(t:ℂ)*w)) = Complex.log (z+(b:ℂ)*w)-Complex.log (z+(a:ℂ)*w) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ complex_log_line_hasDerivAt z w t (h t ht))
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.div (by fun_prop)
  intro t ht he
  exact h t ht (by rw [he]; simp)

/-- The logarithm branch only needs the actual slit-plane condition on the
line segment, so positive-real crossings are allowed. -/
theorem complex_log_line_slit_hasDerivAt (z w : ℂ) (t : ℝ)
    (hs : z+(t:ℂ)*w ∈ Complex.slitPlane) :
    HasDerivAt (fun s : ℝ ↦ Complex.log (z+(s:ℂ)*w)) (w/(z+(t:ℂ)*w)) t := by
  have hd : HasDerivAt (fun s : ℂ ↦ z+s*w) w (t:ℂ) := by
    simpa using (hasDerivAt_id (t:ℂ)).mul_const w |>.const_add z
  have hc := ((Complex.hasDerivAt_log hs).comp (t:ℂ) hd).comp_ofReal
  have hc' : HasDerivAt (fun s : ℝ ↦ Complex.log (z+(s:ℂ)*w))
      ((z+(t:ℂ)*w)⁻¹*w) t := hc
  simpa only [div_eq_mul_inv,mul_comm] using hc'

theorem complex_inverse_line_slit_integral (z w : ℂ) (a b : ℝ)
    (h : ∀ t ∈ [[a,b]], z+(t:ℂ)*w ∈ Complex.slitPlane) :
    (∫ t : ℝ in a..b, w/(z+(t:ℂ)*w)) = Complex.log (z+(b:ℂ)*w)-Complex.log (z+(a:ℂ)*w) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ complex_log_line_slit_hasDerivAt z w t (h t ht))
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div (by fun_prop) (fun t ht ↦ Complex.slitPlane_ne_zero (h t ht))

/-- The integral of the inverse differential on the actual normalized lattice
parallelogram is `2πi`. The boundary is traversed positively; branch jumps are proved. -/
theorem nomeParallelogram_inverse_integral (τ : UpperHalfPlane) :
    (∫ t : ℝ in (-1/2)..(1/2), 1/((t:ℂ)-(τ:ℂ)/2))-
      (∫ t : ℝ in (-1/2)..(1/2), 1/((t:ℂ)+(τ:ℂ)/2))+
      (∫ s : ℝ in (-1/2)..(1/2), (τ:ℂ)/((1/2:ℂ)+(s:ℂ)*(τ:ℂ)))-
      (∫ s : ℝ in (-1/2)..(1/2), (τ:ℂ)/((-1/2:ℂ)+(s:ℂ)*(τ:ℂ))) = theta := by
  have htop : ∀ t ∈ [[(-1/2:ℝ),1/2]], (τ:ℂ)/2+(t:ℂ)*1 ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    right
    simp only [Complex.add_im,Complex.div_ofNat_im,mul_one,Complex.ofReal_im,add_zero]
    exact (div_pos τ.im_pos (by norm_num)).ne'
  have hbottom : ∀ t ∈ [[(-1/2:ℝ),1/2]], (τ:ℂ)/2+(t:ℂ)*(-1) ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    right
    simp only [Complex.add_im,Complex.div_ofNat_im,mul_neg,mul_one,Complex.neg_im,Complex.ofReal_im,neg_zero,add_zero]
    exact (div_pos τ.im_pos (by norm_num)).ne'
  have hright : ∀ s ∈ [[(-1/2:ℝ),1/2]], (1/2:ℂ)+(s:ℂ)*(τ:ℂ) ∈ Complex.slitPlane := by
    intro s hs
    rw [Complex.mem_slitPlane_iff]
    by_cases h : s=0
    · left; simp [h]
    · right
      simpa using mul_ne_zero h τ.im_pos.ne'
  have hleft : ∀ s ∈ [[(-1/2:ℝ),1/2]], (1/2:ℂ)+(s:ℂ)*(-(τ:ℂ)) ∈ Complex.slitPlane := by
    intro s hs
    rw [Complex.mem_slitPlane_iff]
    by_cases h : s=0
    · left; simp [h]
    · right
      simpa using mul_ne_zero h (neg_ne_zero.mpr τ.im_pos.ne')
  have hB := complex_inverse_line_slit_integral ((τ:ℂ)/2) (-1) (-1/2) (1/2) hbottom
  have hT := complex_inverse_line_slit_integral ((τ:ℂ)/2) 1 (-1/2) (1/2) htop
  have hR := complex_inverse_line_slit_integral (1/2) (τ:ℂ) (-1/2) (1/2) hright
  have hL := complex_inverse_line_slit_integral (1/2) (-(τ:ℂ)) (-1/2) (1/2) hleft
  have hbe (t : ℝ) : (-1:ℂ)/((τ:ℂ)/2+(t:ℂ)*(-1)) = 1/((t:ℂ)-(τ:ℂ)/2) := by
    rw [show (τ:ℂ)/2+(t:ℂ)*(-1) = -((t:ℂ)-(τ:ℂ)/2) by ring,div_neg]
    ring
  have hle (s : ℝ) : (-(τ:ℂ))/((1/2:ℂ)+(s:ℂ)*(-(τ:ℂ))) = (τ:ℂ)/((-1/2:ℂ)+(s:ℂ)*(τ:ℂ)) := by
    rw [show (1/2:ℂ)+(s:ℂ)*(-(τ:ℂ)) = -((-1/2:ℂ)+(s:ℂ)*(τ:ℂ)) by ring,neg_div_neg_eq]
  simp only [hbe,hle] at hB hL
  simp only [mul_one,add_comm] at hT
  let A : ℂ := (1/2:ℂ)+(τ:ℂ)/2
  let B : ℂ := (-1/2:ℂ)+(τ:ℂ)/2
  have ha : (τ:ℂ)/2+(-(1/2):ℂ)=B := by dsimp [B]; ring
  have hb : (τ:ℂ)/2+(1/2:ℂ)=A := by dsimp [A]; ring
  have hc : (1/2:ℂ)+(-(1/2):ℂ)*(τ:ℂ) = -B := by dsimp [B]; ring
  have hd : (1/2:ℂ)+(1/2:ℂ)*(-(τ:ℂ)) = -B := by dsimp [B]; ring
  have he : (1/2:ℂ)+(-(1/2):ℂ)*(-(τ:ℂ)) = A := by dsimp [A]; ring
  norm_num only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat] at hB hT hR hL
  rw [ha,hb] at hB hT
  have hRa : (1/2:ℂ)+(1/2:ℂ)*(τ:ℂ) = A := by dsimp [A]; ring
  rw [hc,hRa] at hR
  rw [hd,he] at hL
  have hj := complex_log_neg_upper (z := B) (by
    dsimp [B]; simpa using div_pos τ.im_pos (by norm_num : (0:ℝ)<2))
  have hnegR : (-1/2:ℝ) = -(1/2:ℝ) := by ring
  have hnegC : (-1/2:ℂ) = -(1/2:ℂ) := by ring
  rw [hnegR,hnegC]
  rw [hB,hT,hR,hL,hj]
  unfold theta
  ring

/-- A point of the centered fundamental parallelogram belongs to the lattice
only when it is zero. The proof uses the actual lattice basis, not a domain hypothesis. -/
theorem nomeParallelogram_no_nonzero_lattice (τ : UpperHalfPlane) (x y : ℝ)
    (hx : x ∈ [[(-1/2:ℝ),1/2]]) (hy : y ∈ [[(-1/2:ℝ),1/2]]) :
    (x:ℂ)+(y:ℂ)*(τ:ℂ) ∉ ((nomePeriodPair τ).lattice:Set ℂ) \ {0} := by
  rintro ⟨hl,hn⟩
  obtain ⟨m,n,he⟩ := (nomePeriodPair τ).mem_lattice.mp hl
  have hi : y*τ.im = (n:ℝ)*τ.im := by
    simpa [nomePeriodPair] using (congrArg Complex.im he).symm
  have hyn : y = (n:ℝ) := (mul_right_cancel₀ τ.im_pos.ne') hi
  have hxm : x = (m:ℝ) := by
    have hr := congrArg Complex.re he
    simp only [nomePeriodPair,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.intCast_re,Complex.intCast_im,mul_one] at hr
    rw [hyn] at hr
    linarith
  have hbounds : (-1/2:ℝ) ≤ 1/2 := by norm_num
  have hx' : -1/2 ≤ x ∧ x ≤ 1/2 := by
    rw [uIcc_of_le hbounds] at hx
    exact hx
  have hy' : -1/2 ≤ y ∧ y ≤ 1/2 := by
    rw [uIcc_of_le hbounds] at hy
    exact hy
  have hm : m=0 := by
    have hm1 : (-1:ℝ) < (m:ℝ) := by rw [← hxm]; linarith
    have hm2 : (m:ℝ) < (1:ℝ) := by rw [← hxm]; linarith
    have hm1' : (-1:ℤ)<m := by exact_mod_cast hm1
    have hm2' : m<(1:ℤ) := by exact_mod_cast hm2
    omega
  have hn' : n=0 := by
    have hn1 : (-1:ℝ) < (n:ℝ) := by rw [← hyn]; linarith
    have hn2 : (n:ℝ) < (1:ℝ) := by rw [← hyn]; linarith
    have hn1' : (-1:ℤ)<n := by exact_mod_cast hn1
    have hn2' : n<(1:ℤ) := by exact_mod_cast hn2
    omega
  have hzero : (x:ℂ)+(y:ℂ)*(τ:ℂ) = 0 := by
    rw [hxm,hyn,hm,hn']; simp
  exact hn (by simpa using hzero)

/-- The genuine regular zeta tail has no singularities on the whole centered
fundamental parallelogram, including its origin. -/
theorem nomeParallelogram_zetaTail_analytic (τ : UpperHalfPlane) (x y : ℝ)
    (hx : x ∈ [[(-1/2:ℝ),1/2]]) (hy : y ∈ [[(-1/2:ℝ),1/2]]) :
    AnalyticAt ℂ (fun z ↦ ∑' l : (nomePeriodPair τ).lattice,
      if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z) ((x:ℂ)+(y:ℂ)*(τ:ℂ)) := by
  let L := nomePeriodPair τ
  have hd : DifferentiableOn ℂ (fun z ↦ ∑' l : L.lattice,
      if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z) ((L.lattice:Set ℂ) \ {0})ᶜ := by
    apply (hasSumLocallyUniformly_weierstrassZetaTail L).hasSumLocallyUniformlyOn.differentiableOn
      (U := ((L.lattice:Set ℂ) \ {0})ᶜ) _ L.isOpen_compl_lattice_sdiff
    apply Filter.Eventually.of_forall
    intro s
    apply DifferentiableOn.fun_sum
    intro l _ z hz
    split_ifs with h0
    · exact differentiableWithinAt_const 0
    · exact (weierstrassZetaTerm_hasDerivAt h0 (by
        intro hh; exact hz ⟨hh ▸ l.property,by simpa [hh] using h0⟩)).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (L.isOpen_compl_lattice_sdiff.mem_nhds
    (nomeParallelogram_no_nonzero_lattice τ x y hx hy))

/-- Every nonzero point of the actual centered fundamental parallelogram is
outside the lattice; the four boundary segments therefore have no poles. -/
theorem nomeParallelogram_nonzero_no_poles (τ : UpperHalfPlane) (x y : ℝ)
    (hx : x ∈ [[(-1/2:ℝ),1/2]]) (hy : y ∈ [[(-1/2:ℝ),1/2]])
    (hxy : x ≠ 0 ∨ y ≠ 0) : (x:ℂ)+(y:ℂ)*(τ:ℂ) ∉ (nomePeriodPair τ).lattice := by
  intro hl
  have hn := nomeParallelogram_no_nonzero_lattice τ x y hx hy
  have hzero : (x:ℂ)+(y:ℂ)*(τ:ℂ)=0 := by
    by_contra hh
    exact hn ⟨hl,by simpa using hh⟩
  have hi : y*τ.im=0 := by simpa using congrArg Complex.im hzero
  have hy0 : y=0 := (mul_eq_zero.mp hi).resolve_right τ.im_pos.ne'
  have hx0 : x=0 := by simpa [hy0] using congrArg Complex.re hzero
  exact hxy.elim (fun h ↦ h hx0) (fun h ↦ h hy0)

/-- The actual boundary functional for the centered normalized fundamental domain. -/
def nomeParallelogramBoundary (τ : UpperHalfPlane) (F : ℂ → ℂ) : ℂ :=
    (∫ t : ℝ in (-1/2)..(1/2), F ((t:ℂ)-(τ:ℂ)/2))-
      (∫ t : ℝ in (-1/2)..(1/2), F ((t:ℂ)+(τ:ℂ)/2))+
      (τ:ℂ)*(∫ s : ℝ in (-1/2)..(1/2), F ((1/2:ℂ)+(s:ℂ)*(τ:ℂ)))-
      (τ:ℂ)*(∫ s : ℝ in (-1/2)..(1/2), F ((-1/2:ℂ)+(s:ℂ)*(τ:ℂ)))

/-- The analytic zeta tail has zero integral on the actual fundamental boundary. -/
theorem nomeParallelogram_zetaTail_integral (τ : UpperHalfPlane) :
    nomeParallelogramBoundary τ (fun z ↦ ∑' l : (nomePeriodPair τ).lattice,
      if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z) = 0 := by
  let F : ℂ → ℂ := fun z ↦ ∑' l : (nomePeriodPair τ).lattice,
    if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z
  have h := parallelogram_integral_zero F 1 (τ:ℂ) (-1/2) (1/2) (-1/2) (1/2) (by
    intro p hp
    rw [complexParallelogram_apply,mul_one]
    exact (nomeParallelogram_zetaTail_analytic τ p.1 p.2 hp.1 hp.2).differentiableAt)
  have he (t : ℝ) : (t:ℂ)*1+((-1/2:ℝ):ℂ)*(τ:ℂ) = (t:ℂ)-(τ:ℂ)/2 := by push_cast; ring
  have ht (t : ℝ) : (t:ℂ)*1+((1/2:ℝ):ℂ)*(τ:ℂ) = (t:ℂ)+(τ:ℂ)/2 := by push_cast; ring
  have hr (t : ℝ) : ((1/2:ℝ):ℂ)*1+(t:ℂ)*(τ:ℂ) = (1/2:ℂ)+(t:ℂ)*(τ:ℂ) := by push_cast; ring
  have hl (t : ℝ) : ((-1/2:ℝ):ℂ)*1+(t:ℂ)*(τ:ℂ) = (-1/2:ℂ)+(t:ℂ)*(τ:ℂ) := by push_cast; ring
  simp only [he,ht,hr,hl,one_mul] at h
  exact h

/-- Holomorphy on all four actual boundary segments yields genuine integrability. -/
theorem nomeParallelogram_zeta_integrable (τ : UpperHalfPlane) :
    IntervalIntegrable (fun t : ℝ ↦ weierstrassZeta (nomePeriodPair τ) ((t:ℂ)-(τ:ℂ)/2)) volume (-1/2) (1/2) ∧
    IntervalIntegrable (fun t : ℝ ↦ weierstrassZeta (nomePeriodPair τ) ((t:ℂ)+(τ:ℂ)/2)) volume (-1/2) (1/2) ∧
    IntervalIntegrable (fun t : ℝ ↦ weierstrassZeta (nomePeriodPair τ) ((1/2:ℂ)+(t:ℂ)*(τ:ℂ))) volume (-1/2) (1/2) ∧
    IntervalIntegrable (fun t : ℝ ↦ weierstrassZeta (nomePeriodPair τ) ((-1/2:ℂ)+(t:ℂ)*(τ:ℂ))) volume (-1/2) (1/2) := by
  have hneg : (-1/2:ℝ) ∈ [[(-1/2:ℝ),1/2]] := left_mem_uIcc
  have hpos : (1/2:ℝ) ∈ [[(-1/2:ℝ),1/2]] := right_mem_uIcc
  have hb (t : ℝ) (ht : t ∈ [[(-1/2:ℝ),1/2]]) :
      (t:ℂ)-(τ:ℂ)/2 ∉ (nomePeriodPair τ).lattice := by
    have h := nomeParallelogram_nonzero_no_poles τ t (-1/2) ht hneg (Or.inr (by norm_num))
    have he : (t:ℂ)+((-1/2:ℝ):ℂ)*(τ:ℂ) = (t:ℂ)-(τ:ℂ)/2 := by push_cast; ring
    rw [he] at h
    exact h
  have ht (t : ℝ) (ht : t ∈ [[(-1/2:ℝ),1/2]]) :
      (t:ℂ)+(τ:ℂ)/2 ∉ (nomePeriodPair τ).lattice := by
    have h := nomeParallelogram_nonzero_no_poles τ t (1/2) ht hpos (Or.inr (by norm_num))
    have he : (t:ℂ)+((1/2:ℝ):ℂ)*(τ:ℂ) = (t:ℂ)+(τ:ℂ)/2 := by push_cast; ring
    rw [he] at h
    exact h
  have hr (t : ℝ) (ht : t ∈ [[(-1/2:ℝ),1/2]]) :
      (1/2:ℂ)+(t:ℂ)*(τ:ℂ) ∉ (nomePeriodPair τ).lattice := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      nomeParallelogram_nonzero_no_poles τ (1/2) t hpos ht (Or.inl (by norm_num))
  have hl (t : ℝ) (ht : t ∈ [[(-1/2:ℝ),1/2]]) :
      (-1/2:ℂ)+(t:ℂ)*(τ:ℂ) ∉ (nomePeriodPair τ).lattice := by
    simpa only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat] using
      nomeParallelogram_nonzero_no_poles τ (-1/2) t hneg ht (Or.inl (by norm_num))
  refine ⟨?_,?_,?_,?_⟩ <;> apply ContinuousOn.intervalIntegrable
  · intro t h
    have hc : ContinuousAt (fun s : ℝ ↦ (s:ℂ)-(τ:ℂ)/2) t := by fun_prop
    have hZ : ContinuousAt (weierstrassZeta (nomePeriodPair τ)) ((fun s : ℝ ↦ (s:ℂ)-(τ:ℂ)/2) t) :=
      (analyticAt_weierstrassZeta _ (hb t h)).continuousAt
    exact (ContinuousAt.comp (f := fun s : ℝ ↦ (s:ℂ)-(τ:ℂ)/2) hZ hc).continuousWithinAt
  · intro t h
    have hc : ContinuousAt (fun s : ℝ ↦ (s:ℂ)+(τ:ℂ)/2) t := by fun_prop
    have hZ : ContinuousAt (weierstrassZeta (nomePeriodPair τ)) ((fun s : ℝ ↦ (s:ℂ)+(τ:ℂ)/2) t) :=
      (analyticAt_weierstrassZeta _ (ht t h)).continuousAt
    exact (ContinuousAt.comp (f := fun s : ℝ ↦ (s:ℂ)+(τ:ℂ)/2) hZ hc).continuousWithinAt
  · intro t h
    have hc : ContinuousAt (fun s : ℝ ↦ (1/2:ℂ)+(s:ℂ)*(τ:ℂ)) t := by fun_prop
    have hZ : ContinuousAt (weierstrassZeta (nomePeriodPair τ)) ((fun s : ℝ ↦ (1/2:ℂ)+(s:ℂ)*(τ:ℂ)) t) :=
      (analyticAt_weierstrassZeta _ (hr t h)).continuousAt
    exact (ContinuousAt.comp (f := fun s : ℝ ↦ (1/2:ℂ)+(s:ℂ)*(τ:ℂ)) hZ hc).continuousWithinAt
  · intro t h
    have hc : ContinuousAt (fun s : ℝ ↦ (-1/2:ℂ)+(s:ℂ)*(τ:ℂ)) t := by fun_prop
    have hZ : ContinuousAt (weierstrassZeta (nomePeriodPair τ)) ((fun s : ℝ ↦ (-1/2:ℂ)+(s:ℂ)*(τ:ℂ)) t) :=
      (analyticAt_weierstrassZeta _ (hl t h)).continuousAt
    exact (ContinuousAt.comp (f := fun s : ℝ ↦ (-1/2:ℂ)+(s:ℂ)*(τ:ℂ)) hZ hc).continuousWithinAt

/-- Actual four-segment integrability, with no claim about interior holomorphy. -/
def NomeBoundaryIntegrable (τ : UpperHalfPlane) (F : ℂ → ℂ) : Prop :=
    IntervalIntegrable (fun t : ℝ ↦ F ((t:ℂ)-(τ:ℂ)/2)) volume (-1/2) (1/2) ∧
    IntervalIntegrable (fun t : ℝ ↦ F ((t:ℂ)+(τ:ℂ)/2)) volume (-1/2) (1/2) ∧
    IntervalIntegrable (fun t : ℝ ↦ F ((1/2:ℂ)+(t:ℂ)*(τ:ℂ))) volume (-1/2) (1/2) ∧
    IntervalIntegrable (fun t : ℝ ↦ F ((-1/2:ℂ)+(t:ℂ)*(τ:ℂ))) volume (-1/2) (1/2)

/-- Integrability on the actual boundary follows from continuity at its genuine
points, avoiding any assumed period entries or abstract comparison isomorphism. -/
theorem nomeBoundaryIntegrable_of_continuous (τ : UpperHalfPlane) (F : ℂ → ℂ)
    (hF : ∀ x ∈ [[(-1/2:ℝ),1/2]], ∀ y ∈ [[(-1/2:ℝ),1/2]],
      x ≠ 0 ∨ y ≠ 0 → ContinuousAt F ((x:ℂ)+(y:ℂ)*(τ:ℂ))) : NomeBoundaryIntegrable τ F := by
  have hneg : (-1/2:ℝ) ∈ [[(-1/2:ℝ),1/2]] := left_mem_uIcc
  have hpos : (1/2:ℝ) ∈ [[(-1/2:ℝ),1/2]] := right_mem_uIcc
  refine ⟨?_,?_,?_,?_⟩ <;> apply ContinuousOn.intervalIntegrable
  · intro t ht
    have hb := hF t ht (-1/2) hneg (Or.inr (by norm_num))
    have he : (t:ℂ)+((-1/2:ℝ):ℂ)*(τ:ℂ) = (t:ℂ)-(τ:ℂ)/2 := by push_cast; ring
    rw [he] at hb
    exact (ContinuousAt.comp (f := fun t : ℝ ↦ (t:ℂ)-(τ:ℂ)/2) hb (by fun_prop)).continuousWithinAt
  · intro t ht
    have hb := hF t ht (1/2) hpos (Or.inr (by norm_num))
    have he : (t:ℂ)+((1/2:ℝ):ℂ)*(τ:ℂ) = (t:ℂ)+(τ:ℂ)/2 := by push_cast; ring
    rw [he] at hb
    exact (ContinuousAt.comp (f := fun t : ℝ ↦ (t:ℂ)+(τ:ℂ)/2) hb (by fun_prop)).continuousWithinAt
  · intro t ht
    have hb := hF (1/2) hpos t ht (Or.inl (by norm_num))
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hb
    exact (ContinuousAt.comp (f := fun t : ℝ ↦ (1/2:ℂ)+(t:ℂ)*(τ:ℂ)) hb (by fun_prop)).continuousWithinAt
  · intro t ht
    have hb := hF (-1/2) hneg t ht (Or.inl (by norm_num))
    simp only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat] at hb
    exact (ContinuousAt.comp (f := fun t : ℝ ↦ (-1/2:ℂ)+(t:ℂ)*(τ:ℂ)) hb (by fun_prop)).continuousWithinAt

/-- Linearity of the true boundary functional where all actual integrals exist. -/
theorem nomeParallelogramBoundary_add (τ : UpperHalfPlane) {F G : ℂ → ℂ}
    (hF : NomeBoundaryIntegrable τ F) (hG : NomeBoundaryIntegrable τ G) :
    nomeParallelogramBoundary τ (fun z ↦ F z+G z) =
      nomeParallelogramBoundary τ F+nomeParallelogramBoundary τ G := by
  unfold nomeParallelogramBoundary
  rw [intervalIntegral.integral_add hF.1 hG.1,
    intervalIntegral.integral_add hF.2.1 hG.2.1,
    intervalIntegral.integral_add hF.2.2.1 hG.2.2.1,
    intervalIntegral.integral_add hF.2.2.2 hG.2.2.2]
  ring

/-- The actual zeta integral around the centered fundamental parallelogram is θ.
The pole contribution is calculated with logarithm branches, and the analytic tail
contribution with Green's theorem. -/
theorem nomeParallelogram_zeta_integral (τ : UpperHalfPlane) :
    nomeParallelogramBoundary τ (weierstrassZeta (nomePeriodPair τ)) = theta := by
  let L := nomePeriodPair τ
  let F : ℂ → ℂ := fun z ↦ ∑' l : L.lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z
  have hF : NomeBoundaryIntegrable τ F := nomeBoundaryIntegrable_of_continuous τ F (by
    intro x hx y hy _
    exact (nomeParallelogram_zetaTail_analytic τ x y hx hy).continuousAt)
  have hI : NomeBoundaryIntegrable τ (fun z ↦ 1/z) := nomeBoundaryIntegrable_of_continuous τ _ (by
    intro x hx y hy hxy
    have hp := nomeParallelogram_nonzero_no_poles τ x y hx hy hxy
    have h0 : (x:ℂ)+(y:ℂ)*(τ:ℂ) ≠ 0 := by intro hh; exact hp (hh ▸ zero_mem L.lattice)
    exact continuousAt_const.div continuousAt_id h0)
  change nomeParallelogramBoundary τ (fun z ↦ 1/z+F z) = theta
  rw [nomeParallelogramBoundary_add τ hI hF,nomeParallelogram_zetaTail_integral,add_zero]
  unfold nomeParallelogramBoundary
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  have he (w : ℂ) : (τ:ℂ)*(1/w) = (τ:ℂ)/w := by ring
  simp only [he]
  exact nomeParallelogram_inverse_integral τ

/-- The actual Legendre relation in the normalized lattice `(1,τ)`, with the
quasi-periods produced from the real zeta series rather than given as hypotheses. -/
theorem nome_legendre_relation (τ : UpperHalfPlane) :
    (τ:ℂ)*weierstrassQuasiPeriod (nomePeriodPair τ) ⟨1,(nomePeriodPair τ).ω₁_mem_lattice⟩-
      weierstrassQuasiPeriod (nomePeriodPair τ) ⟨(τ:ℂ),(nomePeriodPair τ).ω₂_mem_lattice⟩ = theta := by
  let L := nomePeriodPair τ
  let η1 := weierstrassQuasiPeriod L ⟨1,L.ω₁_mem_lattice⟩
  let η2 := weierstrassQuasiPeriod L ⟨(τ:ℂ),L.ω₂_mem_lattice⟩
  have hp (t : ℝ) (ht : t ∈ [[(-1/2:ℝ),1/2]]) : (t:ℂ)-(τ:ℂ)/2 ∉ L.lattice := by
    have hh := nomeParallelogram_nonzero_no_poles τ t (-1/2) ht left_mem_uIcc (Or.inr (by norm_num))
    have he : (t:ℂ)+((-1/2:ℝ):ℂ)*(τ:ℂ) = (t:ℂ)-(τ:ℂ)/2 := by push_cast; ring
    rw [he] at hh
    exact hh
  have hq (t : ℝ) (ht : t ∈ [[(-1/2:ℝ),1/2]]) : (-1/2:ℂ)+(t:ℂ)*(τ:ℂ) ∉ L.lattice := by
    have hh := nomeParallelogram_nonzero_no_poles τ (-1/2) t left_mem_uIcc ht (Or.inl (by norm_num))
    simpa only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat] using hh
  have hT (t : ℝ) (ht : t ∈ [[(-1/2:ℝ),1/2]]) :
      weierstrassZeta L ((t:ℂ)+(τ:ℂ)/2) = weierstrassZeta L ((t:ℂ)-(τ:ℂ)/2)+η2 := by
    have hh := weierstrassZeta_add_lattice L ⟨(τ:ℂ),L.ω₂_mem_lattice⟩ (hp t ht)
    rw [show (t:ℂ)-(τ:ℂ)/2+(τ:ℂ) = (t:ℂ)+(τ:ℂ)/2 by ring] at hh
    linear_combination hh
  have hR (t : ℝ) (ht : t ∈ [[(-1/2:ℝ),1/2]]) :
      weierstrassZeta L ((1/2:ℂ)+(t:ℂ)*(τ:ℂ)) = weierstrassZeta L ((-1/2:ℂ)+(t:ℂ)*(τ:ℂ))+η1 := by
    have hh := weierstrassZeta_add_lattice L ⟨1,L.ω₁_mem_lattice⟩ (hq t ht)
    rw [show (-1/2:ℂ)+(t:ℂ)*(τ:ℂ)+1 = (1/2:ℂ)+(t:ℂ)*(τ:ℂ) by ring] at hh
    linear_combination hh
  have hTi := intervalIntegral.integral_congr (μ := volume) (a := (-1/2:ℝ)) (b := (1/2:ℝ)) hT
  have hRi := intervalIntegral.integral_congr (μ := volume) (a := (-1/2:ℝ)) (b := (1/2:ℝ)) hR
  have hInt := nomeParallelogram_zeta_integrable τ
  rw [intervalIntegral.integral_add hInt.1 intervalIntegrable_const] at hTi
  rw [intervalIntegral.integral_add hInt.2.2.2 intervalIntegrable_const] at hRi
  have hc (η : ℂ) : (∫ t : ℝ in (-1/2)..(1/2), η) = η := by
    rw [intervalIntegral.integral_const]
    norm_num
  rw [hc] at hTi hRi
  have hB := nomeParallelogram_zeta_integral τ
  unfold nomeParallelogramBoundary at hB
  rw [hTi,hRi] at hB
  change (τ:ℂ)*η1-η2 = theta
  linear_combination hB

end Bertrand325
