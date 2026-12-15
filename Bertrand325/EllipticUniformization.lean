module

public import Bertrand325.EllipticAnalytic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology NNReal
open Filter Set
namespace Bertrand325

/-- The actual second-order elliptic differential equation in first-order form. -/
def weierstrassVectorField (L : PeriodPair) (v : ℂ × ℂ) : ℂ × ℂ :=
  (v.2,6*v.1^2-L.g₂/2)

/-- Local Lipschitz continuity is proved for the actual polynomial vector field. -/
theorem weierstrassVectorField_locally_lipschitz (L : PeriodPair) (v : ℂ × ℂ) :
    ∃ K : ℝ≥0, ∃ S ∈ 𝓝 v, LipschitzOnWith K (weierstrassVectorField L) S := by
  have h : ContDiff ℝ 1 (weierstrassVectorField L) := by
    unfold weierstrassVectorField
    fun_prop
  exact h.contDiffAt.exists_lipschitzOnWith

/-- The true translated Weierstrass coordinates solve this ODE on any non-pole. -/
theorem translatedWeierstrass_hasDerivAt (L : PeriodPair) (z : ℂ) (t : ℝ)
    (hz : z+(t:ℂ) ∉ L.lattice) :
    HasDerivAt (fun s : ℝ ↦ (L.weierstrassP (z+s),L.derivWeierstrassP (z+s)))
      (weierstrassVectorField L (L.weierstrassP (z+t),L.derivWeierstrassP (z+t))) t := by
  have hp : HasDerivAt L.weierstrassP (L.derivWeierstrassP (z+t)) (z+t) := by
    have h := (L.analyticOnNhd_weierstrassP (z+t) hz).differentiableAt.hasDerivAt
    simpa only [L.deriv_weierstrassP] using h
  have hd : HasDerivAt L.derivWeierstrassP (6*L.weierstrassP (z+t)^2-L.g₂/2) (z+t) := by
    rw [← weierstrass_second_deriv L hz]
    exact (L.analyticOnNhd_derivWeierstrassP (z+t) hz).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun s : ℂ ↦ z+s) 1 (t:ℂ) := (hasDerivAt_id _).const_add z
  have h := (hp.comp (t:ℂ) hc).comp_ofReal.prodMk ((hd.comp (t:ℂ) hc).comp_ofReal)
  simpa only [weierstrassVectorField,mul_one,Function.comp_def] using h

/-- Equal actual coordinates give equal translated analytic germs on the real line,
by uniqueness of the elliptic differential equation. -/
theorem translatedWeierstrass_real_germ_eq (L : PeriodPair) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (he : (L.weierstrassP z,L.derivWeierstrassP z) =
      (L.weierstrassP w,L.derivWeierstrassP w)) :
    (fun t : ℝ ↦ (L.weierstrassP (z+t),L.derivWeierstrassP (z+t))) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ (L.weierstrassP (w+t),L.derivWeierstrassP (w+t))) := by
  let f : ℝ → ℂ × ℂ := fun t ↦ (L.weierstrassP (z+t),L.derivWeierstrassP (z+t))
  let g : ℝ → ℂ × ℂ := fun t ↦ (L.weierstrassP (w+t),L.derivWeierstrassP (w+t))
  obtain ⟨K,S,hS,hLip⟩ := weierstrassVectorField_locally_lipschitz L (f 0)
  have hpz : ∀ᶠ t : ℝ in 𝓝 0, z+(t:ℂ) ∉ L.lattice := by
    have ht : ContinuousAt (fun t : ℝ ↦ z+(t:ℂ)) 0 := by fun_prop
    exact ht.preimage_mem_nhds (by simpa using L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hpw : ∀ᶠ t : ℝ in 𝓝 0, w+(t:ℂ) ∉ L.lattice := by
    have ht : ContinuousAt (fun t : ℝ ↦ w+(t:ℂ)) 0 := by fun_prop
    exact ht.preimage_mem_nhds (by simpa using L.isClosed_lattice.isOpen_compl.mem_nhds hw)
  have hf0 : ContinuousAt f 0 := by
    simpa [f] using (translatedWeierstrass_hasDerivAt L z 0 (by simpa using hz)).continuousAt
  have hg0 : ContinuousAt g 0 := by
    simpa [g] using (translatedWeierstrass_hasDerivAt L w 0 (by simpa using hw)).continuousAt
  have hzero : f 0 = g 0 := by simpa [f,g] using he
  have hfs : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ S := hf0.preimage_mem_nhds hS
  have hgs : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ S := hg0.preimage_mem_nhds (hzero ▸ hS)
  exact ODE_solution_unique_of_eventually (v := fun _ ↦ weierstrassVectorField L)
    (s := fun _ ↦ S) (Eventually.of_forall fun _ ↦ hLip)
    ((hpz.and hfs).mono fun t ht ↦ ⟨translatedWeierstrass_hasDerivAt L z t ht.1,ht.2⟩)
    ((hpw.and hgs).mono fun t ht ↦ ⟨translatedWeierstrass_hasDerivAt L w t ht.1,ht.2⟩) hzero

/-- Equality of meromorphic functions on a real germ implies equality on the
punctured complex germ. -/
theorem meromorphic_germ_eq_of_real_germ {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0)
    (he : (fun t : ℝ ↦ f t) =ᶠ[𝓝 0] (fun t : ℝ ↦ g t)) :
    f =ᶠ[𝓝[≠] 0] g := by
  apply (hf.frequently_eq_iff_eventuallyEq hg).mp
  by_contra hh
  rw [not_frequently] at hh
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  have hbad := ht.eventually hh
  have hgood : ∀ᶠ t : ℝ in 𝓝[≠] 0, f t = g t := nhdsWithin_le_nhds he
  obtain ⟨t,ht,hne⟩ := (hgood.and hbad).exists
  exact hne ht

/-- Equality of actual Weierstrass coordinates implies equality of translated
meromorphic germs, with no uniformization assumption. -/
theorem translatedWeierstrass_complex_germ_eq (L : PeriodPair) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (he : (L.weierstrassP z,L.derivWeierstrassP z) =
      (L.weierstrassP w,L.derivWeierstrassP w)) :
    (fun t : ℂ ↦ L.weierstrassP (z+t)) =ᶠ[𝓝[≠] 0]
      (fun t : ℂ ↦ L.weierstrassP (w+t)) := by
  have hP (u : ℂ) (hu : u ∉ L.lattice) : AnalyticAt ℂ (fun t ↦ L.weierstrassP (u+t)) 0 := by
    have ha : AnalyticAt ℂ (fun t : ℂ ↦ u+t) 0 := by fun_prop
    have hbase : AnalyticAt ℂ L.weierstrassP (u+0) := by simpa using L.analyticOnNhd_weierstrassP u hu
    simpa only [Function.comp_def] using hbase.comp ha
  exact meromorphic_germ_eq_of_real_germ (hP z hz).meromorphicAt (hP w hw).meromorphicAt
    ((translatedWeierstrass_real_germ_eq L hz hw he).mono fun t ht ↦ congrArg Prod.fst ht)

/-- Equality of one meromorphic germ propagates over the whole complex plane.
The conclusion is a punctured germ at each point, so poles need no invented values. -/
theorem meromorphic_eq_germ_everywhere {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g)
    (he : f =ᶠ[𝓝[≠] (0:ℂ)] g) (t : ℂ) : f =ᶠ[𝓝[≠] t] g := by
  have hm : MeromorphicOn (f-g) Set.univ := fun z _ ↦ (hf z).sub (hg z)
  have h0 : meromorphicOrderAt (f-g) 0 = ⊤ := meromorphicOrderAt_eq_top_iff.mpr (by
    filter_upwards [he] with z hz
    simpa only [Pi.sub_apply,sub_eq_zero] using hz)
  have ht := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ t) h0
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht] with z hz
  exact sub_eq_zero.mp hz

/-- The actual affine Weierstrass coordinates distinguish points modulo the
actual period lattice. This is the injectivity half of uniformization. -/
theorem weierstrass_coordinates_eq_implies_lattice (L : PeriodPair) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (he : (L.weierstrassP z,L.derivWeierstrassP z) =
      (L.weierstrassP w,L.derivWeierstrassP w)) : w-z ∈ L.lattice := by
  have hm (a : ℂ) : Meromorphic (fun t : ℂ ↦ L.weierstrassP (a+t)) := by
    intro t
    have h := (meromorphicAt_comp_add_const_iff_meromorphicAt (c := a)
      (f := L.weierstrassP) (x := t)).mpr (L.meromorphic_weierstrassP (t+a))
    simpa only [Function.comp_def,add_comm] using h
  have hnear := translatedWeierstrass_complex_germ_eq L hz hw he
  have hall := meromorphic_eq_germ_everywhere (hm z) (hm w) hnear (-z)
  have horder := meromorphicOrderAt_congr hall
  have hp : meromorphicOrderAt (fun t : ℂ ↦ L.weierstrassP (z+t)) (-z) = -2 := by
    have h := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt
      (f := L.weierstrassP) (c := z) (x := -z)
    have h' : meromorphicOrderAt (fun t : ℂ ↦ L.weierstrassP (z+t)) (-z) =
        meromorphicOrderAt L.weierstrassP 0 := by
      have h'' : meromorphicOrderAt (fun t : ℂ ↦ L.weierstrassP (z+t)) (-z) =
          meromorphicOrderAt L.weierstrassP (-z+z) := by
        simpa only [Function.comp_def,add_comm] using h
      rw [neg_add_cancel] at h''
      exact h''
    exact h'.trans (L.order_weierstrassP 0 (zero_mem _))
  rw [hp] at horder
  by_contra hh
  have ha : AnalyticAt ℂ (fun t : ℂ ↦ L.weierstrassP (w+t)) (-z) := by
    have ha : AnalyticAt ℂ (fun t : ℂ ↦ w+t) (-z) := by fun_prop
    have hbase : AnalyticAt ℂ L.weierstrassP (w+(-z)) :=
      L.analyticOnNhd_weierstrassP _ (by simpa [sub_eq_add_neg] using hh)
    simpa only [Function.comp_def] using hbase.comp ha
  have hn := ha.meromorphicOrderAt_nonneg
  rw [← horder] at hn
  have hn' : (0:WithTop ℤ) ≤ ((-2:ℤ):WithTop ℤ) := hn
  have hn'' : (0:ℤ) ≤ (-2:ℤ) := WithTop.coe_le_coe.mp hn'
  omega

/-- The precise fiber equivalence for actual affine Weierstrass coordinates. -/
theorem weierstrass_coordinates_eq_iff_lattice (L : PeriodPair) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    (L.weierstrassP z,L.derivWeierstrassP z) =
      (L.weierstrassP w,L.derivWeierstrassP w) ↔ w-z ∈ L.lattice := by
  constructor
  · exact weierstrass_coordinates_eq_implies_lattice L hz hw
  · intro hh
    have he : w = z+((⟨w-z,hh⟩ : L.lattice):ℂ) := by simp
    rw [he,L.weierstrassP_add_coe,L.derivWeierstrassP_add_coe]

end Bertrand325
