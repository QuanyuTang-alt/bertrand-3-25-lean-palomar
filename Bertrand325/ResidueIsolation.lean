module

public import Bertrand325.ComparisonIsolation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Bertrand325

/-- At precision `g = 1`, the sequence formulation of negligibility:
a fixed exponent strictly larger than one works eventually along the filter. -/
def negligibleAtOne {J : Type*} (l : Filter J) (u : J → ℝ) (x : J → ℝ) : Prop :=
  ∃ a : ℝ, 1 < a ∧ ∀ᶠ j in l, |x j| ≤ Real.exp (-(u j ^ a))

/-- Fixed multiplicative losses in the error can be absorbed by reducing the
exponent, without reaching the threshold `g = 1`. -/
theorem negligibleAtOne_of_le_const_mul {J : Type*} {l : Filter J} {u x y : J → ℝ}
    (hu : Tendsto u l atTop) (hx : negligibleAtOne l u x)
    (C : ℝ) (hC : 0 ≤ C) (hy : ∀ᶠ j in l, |y j| ≤ C * |x j|) :
    negligibleAtOne l u y := by
  obtain ⟨a, ha, hx⟩ := hx
  let b : ℝ := (1 + a) / 2
  have hb : 1 < b := by dsimp [b]; linarith
  have hab : 0 < a - b := by dsimp [b]; linarith
  have hp : Tendsto (fun j => u j ^ (a - b)) l atTop :=
    (tendsto_rpow_atTop hab).comp hu
  refine ⟨b, hb, ?_⟩
  filter_upwards [hx, hy, (tendsto_atTop.mp hu) 1, (tendsto_atTop.mp hp) (1 + C)]
    with j hjx hjy hj1 hjpow
  have hpos : 0 < u j := lt_of_lt_of_le zero_lt_one hj1
  have hbpow : 1 ≤ u j ^ b := Real.one_le_rpow hj1 (by linarith)
  have hsplit : u j ^ a = u j ^ b * u j ^ (a - b) := by
    rw [← Real.rpow_add hpos, show b + (a - b) = a by ring]
  have hdiff : C ≤ u j ^ a - u j ^ b := by
    rw [hsplit]
    have hm := mul_le_mul_of_nonneg_left hjpow (by linarith : 0 ≤ u j ^ b)
    have hm' := mul_le_mul_of_nonneg_left hbpow hC
    nlinarith only [hm, hm']
  have hCe : C ≤ Real.exp (u j ^ a - u j ^ b) :=
    (le_trans hdiff (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
  calc
    |y j| ≤ C * |x j| := hjy
    _ ≤ C * Real.exp (-(u j ^ a)) := mul_le_mul_of_nonneg_left hjx hC
    _ ≤ Real.exp (u j ^ a - u j ^ b) * Real.exp (-(u j ^ a)) :=
      mul_le_mul_of_nonneg_right hCe (Real.exp_nonneg _)
    _ = Real.exp (-(u j ^ b)) := by rw [← Real.exp_add]; congr 1; ring

/-- A negligible real error tends to zero at an infinite scale. -/
theorem negligibleAtOne_tendsto_zero {J : Type*} {l : Filter J} {u x : J → ℝ}
    (hu : Tendsto u l atTop) (hx : negligibleAtOne l u x) : Tendsto x l (𝓝 0) := by
  obtain ⟨a, ha, hx⟩ := hx
  have hpow : Tendsto (fun j => u j ^ a) l atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hu
  have hexp : Tendsto (fun j => Real.exp (-(u j ^ a))) l (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow
  rw [Metric.tendsto_nhds] at hexp ⊢
  intro ε hε
  filter_upwards [hx, hexp ε hε] with j hle hlt
  rw [Real.dist_eq, sub_zero] at hlt ⊢
  exact hle.trans_lt (by simpa [abs_of_nonneg (Real.exp_nonneg _)] using hlt)

/-- Fixed multivariate polynomial evaluation is smooth on the chart. -/
theorem contDiff_mvPolynomial_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ) :
    ContDiff ℂ 1 (fun z : ι → ℂ => MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℂ 1 (fun _ : ι → ℂ => a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simpa using hp.mul (contDiff_apply (𝕜 := ℂ) (F' := fun _ : ι => ℂ) i)

/-- Negligible residue errors stay negligible when evaluating an ordinary chart
polynomial. The norm on the finite tuple is the maximum of coordinate norms. -/
theorem negligible_fixed_polynomial {ι J : Type*} [Fintype ι]
    {l : Filter J} {u : J → ℝ} {q : J → (ι → ℂ)} {p : ι → ℂ}
    (hu : Tendsto u l atTop) (hq : negligibleAtOne l u (fun j => dist (q j) p))
    (P : MvPolynomial ι ℂ) (hP : MvPolynomial.eval p P = 0) :
    negligibleAtOne l u (fun j => ‖MvPolynomial.eval (q j) P‖) := by
  have hlim : Tendsto q l (𝓝 p) := by
    exact tendsto_iff_dist_tendsto_zero.mpr (negligibleAtOne_tendsto_zero hu hq)
  obtain ⟨K, s, hs, hL⟩ := (contDiff_mvPolynomial_eval P).contDiffAt.exists_lipschitzOnWith
    (x := p)
  have hp : p ∈ s := mem_of_mem_nhds hs
  apply negligibleAtOne_of_le_const_mul hu hq (K : ℝ) K.coe_nonneg
  filter_upwards [hlim hs] with j hj
  have h := hL.dist_le_mul (q j) hj p hp
  simpa [hP, dist_zero_right, abs_of_nonneg dist_nonneg, abs_of_nonneg (norm_nonneg _)] using h

/-- The lifting-to-the-original-point step, stated for actual germs. It proves
uniqueness of the lifted graph point; it does not supply a lift or comparison
submersion for any geometric system. -/
theorem germ_eq_of_isolated_polynomial_graph {ι J κ : Type*} [Fintype ι]
    {l : Filter J} {u : J → ℝ} {q : J → (ι → ℂ)} {p : ι → ℂ}
    (G : Set (ι → ℂ)) (P : κ → MvPolynomial ι ℂ) (s : Finset κ)
    (hu : Tendsto u l atTop) (hq : negligibleAtOne l u (fun j => dist (q j) p))
    (hG : ∀ᶠ j in l, q j ∈ G) (hp : ∀ i ∈ s, MvPolynomial.eval p (P i) = 0)
    (hiso : ∀ᶠ x in 𝓝 p, x ∈ G → (∀ i ∈ s, MvPolynomial.eval x (P i) = 0) → x = p)
    (hgap : ∀ i ∈ s, negligibleAtOne l u (fun j => ‖MvPolynomial.eval (q j) (P i)‖) →
      ∀ᶠ j in l, MvPolynomial.eval (q j) (P i) = 0) :
    Germ.ofFun (l := l) q = Germ.ofFun (fun _ => p) := by
  apply Germ.coe_eq.mpr
  apply eventually_eq_of_isolated_graph G (fun i x => MvPolynomial.eval x (P i)) s p hiso
  · exact tendsto_iff_dist_tendsto_zero.mpr (negligibleAtOne_tendsto_zero hu hq)
  · exact hG
  · intro i hi
    exact hgap i hi (negligible_fixed_polynomial hu hq (P i) (hp i hi))

/-- Gap for an explicitly given collection of polynomial sequences is invariant
under equality of the tuple germs. In particular, this is not merely invariance
for fixed equation sequences. The arithmetic bounds defining the collection
are independent of the tuple being evaluated. -/
theorem gap_of_eq_germ {ι J K : Type*} [CommRing K] [Algebra K ℂ]
    {l : Filter J} {u : J → ℝ} {p q : J → (ι → ℂ)}
    (heq : Germ.ofFun (l := l) p = Germ.ofFun q)
    (low : (J → MvPolynomial ι K) → Prop)
    (hgap : ∀ P, low P → negligibleAtOne l u (fun j => ‖MvPolynomial.aeval (q j) (P j)‖) →
      ∀ᶠ j in l, MvPolynomial.aeval (q j) (P j) = 0) :
    ∀ P, low P → negligibleAtOne l u (fun j => ‖MvPolynomial.aeval (p j) (P j)‖) →
      ∀ᶠ j in l, MvPolynomial.aeval (p j) (P j) = 0 := by
  intro P hP hp
  have h := Germ.coe_eq.mp heq
  obtain ⟨a, ha, hpa⟩ := hp
  have hqa : negligibleAtOne l u (fun j => ‖MvPolynomial.aeval (q j) (P j)‖) := by
    refine ⟨a, ha, ?_⟩
    filter_upwards [h, hpa] with j hj hle
    rwa [← hj]
  filter_upwards [h, hgap P hP hqa] with j hj hz
  rwa [hj]

/-- Every fixed complex coordinate tuple is moderate at an infinite scale:
its log-plus norm is bounded already by the first power of the scale. -/
theorem fixed_tuple_moderate {ι J : Type*} [Fintype ι] {l : Filter J} {u : J → ℝ}
    (hu : Tendsto u l atTop) (p : ι → ℂ) :
    ∀ᶠ j in l, Real.log (max 1 ‖p‖) ≤ u j :=
  (tendsto_atTop.mp hu) _

/-- A fixed complex number which is negligible at an infinite scale is zero.
This supplies the standard-number nonvanishing check used after transfer. -/
theorem fixed_negligible_eq_zero {J : Type*} {l : Filter J} [NeBot l] {u : J → ℝ}
    (hu : Tendsto u l atTop) (z : ℂ)
    (hz : negligibleAtOne l u (fun _ => ‖z‖)) : z = 0 := by
  have h := negligibleAtOne_tendsto_zero hu hz
  have he : ‖z‖ = 0 := tendsto_nhds_unique tendsto_const_nhds h
  exact norm_eq_zero.mp he

/-- Coordinate projection preserves negligible distance of finite tuples. -/
theorem negligible_coordinate {ι J : Type*} [Fintype ι] {l : Filter J} {u : J → ℝ}
    {p q : J → (ι → ℂ)} (hp : negligibleAtOne l u (fun j => dist (p j) (q j))) (i : ι) :
    negligibleAtOne l u (fun j => dist (p j i) (q j i)) := by
  obtain ⟨a, ha, h⟩ := hp
  refine ⟨a, ha, ?_⟩
  filter_upwards [h] with j hj
  rw [abs_of_nonneg dist_nonneg] at hj ⊢
  exact (dist_le_pi_dist _ _ i).trans hj

end Bertrand325
