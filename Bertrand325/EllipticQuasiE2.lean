module

public import Bertrand325.EllipticZeta
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
import all Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology
open Filter Set
namespace Bertrand325

/-- The omitted-origin summand giving the actual first zeta quasi-period. -/
def zetaQuasiSummand (l : ℂ) : ℂ :=
  if l=0 then 0 else 2*weierstrassZetaTerm l (1/2)

/-- Actual coordinates of the normalized lattice, with the vertical index first. -/
def nomeLatticeIndex (τ : UpperHalfPlane) : (ℤ × ℤ) ≃ (nomePeriodPair τ).lattice :=
  (Equiv.prodComm ℤ ℤ).trans (nomePeriodPair τ).latticeEquivProd.toEquiv.symm

@[simp] theorem nomeLatticeIndex_val (τ : UpperHalfPlane) (p : ℤ × ℤ) :
    (nomeLatticeIndex τ p : ℂ) = (p.1:ℂ)*(τ:ℂ)+(p.2:ℂ) := by
  rw [nomeLatticeIndex,Equiv.trans_apply]
  change ((nomePeriodPair τ).latticeEquivProd.symm (p.2,p.1) : ℂ) = _
  simpa [nomePeriodPair,mul_one,add_comm] using (nomePeriodPair τ).latticeEquiv_symm_apply (p.2,p.1)

/-- The genuine quasi-period is an absolutely convergent two-integer sum. -/
theorem nomeQuasiPeriod_first_tsum (τ : UpperHalfPlane) :
    weierstrassQuasiPeriod (nomePeriodPair τ) ⟨1,(nomePeriodPair τ).ω₁_mem_lattice⟩ =
      4+∑' p : ℤ × ℤ, zetaQuasiSummand ((p.1:ℂ)*(τ:ℂ)+(p.2:ℂ)) := by
  have hq := weierstrassQuasiPeriod_first (nomePeriodPair τ)
  change weierstrassQuasiPeriod (nomePeriodPair τ) ⟨(nomePeriodPair τ).ω₁,(nomePeriodPair τ).ω₁_mem_lattice⟩ = _
  rw [hq]
  unfold weierstrassZeta
  rw [mul_add,← tsum_mul_left]
  have he : (2:ℂ)*(1/((nomePeriodPair τ).ω₁/2))=4 := by norm_num [nomePeriodPair]
  rw [he]
  congr 1
  rw [← (nomeLatticeIndex τ).tsum_eq]
  apply tsum_congr
  intro p
  rw [nomeLatticeIndex_val]
  change 2*(if (p.1:ℂ)*(τ:ℂ)+(p.2:ℂ)=0 then 0 else weierstrassZetaTerm _ (1/2)) = _
  simp only [zetaQuasiSummand,mul_ite,mul_zero]

/-- A summand identity with the actual half-period, suitable for summation
against the standard absolutely convergent weight-two Eisenstein series. -/
theorem zetaQuasiSummand_formula {l : ℂ} (h0 : l ≠ 0) (hhalf : l ≠ 1/2) :
    zetaQuasiSummand l = 1/(l^2*(1-2*l)) := by
  rw [zetaQuasiSummand,if_neg h0,weierstrassZetaTerm]
  have hh : (1/2:ℂ)-l ≠ 0 := sub_ne_zero.mpr (Ne.symm hhalf)
  field_simp

/-- The singular lattice term at one is removed before evaluating the genuine
zeta series near that point. -/
def zetaTailExceptOne (L : PeriodPair) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, if (l:ℂ)=0 ∨ (l:ℂ)=1 then 0 else weierstrassZetaTerm l z

/-- Actual local uniform convergence of the regularized series. -/
theorem hasSumLocallyUniformly_zetaTailExceptOne (L : PeriodPair) :
    HasSumLocallyUniformly
      (fun (l : L.lattice) z ↦ if (l:ℂ)=0 ∨ (l:ℂ)=1 then 0 else weierstrassZetaTerm l z)
      (zetaTailExceptOne L) := by
  have hs (r : ℝ) (_hr : 0 < r) : Summable (fun l : L.lattice ↦ 2*r^2*‖(l:ℂ)‖^(-3:ℝ)) :=
    (ZLattice.summable_norm_rpow L.lattice (-3) (by simp; norm_num)).mul_left _
  apply L.hasSumLocallyUniformly_aux _ (fun r l ↦ 2*r^2*‖(l:ℂ)‖^(-3:ℝ)) hs
  intro r hr
  refine Filter.eventually_atTop.mpr ⟨2*r,?_⟩
  intro R hR z hz l he
  split_ifs
  · simp only [norm_zero]; positivity
  · exact weierstrassZetaTerm_bound r hr hz (he ▸ hR)

/-- The true regularized zeta tail is analytic at one. -/
theorem zetaTailExceptOne_analytic_one (L : PeriodPair) : AnalyticAt ℂ (zetaTailExceptOne L) 1 := by
  have hd : DifferentiableOn ℂ (zetaTailExceptOne L) ((L.lattice:Set ℂ) \ {0,1})ᶜ := by
    apply (hasSumLocallyUniformly_zetaTailExceptOne L).hasSumLocallyUniformlyOn.differentiableOn
      (U := ((L.lattice:Set ℂ) \ {0,1})ᶜ) _ L.isOpen_compl_lattice_sdiff
    apply Filter.Eventually.of_forall
    intro s
    apply DifferentiableOn.fun_sum
    intro l _ z hz
    split_ifs with h0
    · exact differentiableWithinAt_const 0
    · have hl : (l:ℂ) ≠ 0 ∧ (l:ℂ) ≠ 1 := not_or.mp h0
      exact (weierstrassZetaTerm_hasDerivAt hl.1 (by
        intro hh; exact hz ⟨hh ▸ l.property,by simpa [hh] using hl⟩)).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))

/-- Splitting out the true singular summand in the actual zeta lattice series. -/
theorem nomeZetaTail_split_one (τ : UpperHalfPlane) (z : ℂ) :
    (∑' l : (nomePeriodPair τ).lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z) =
      weierstrassZetaTerm 1 z+zetaTailExceptOne (nomePeriodPair τ) z := by
  classical
  let L := nomePeriodPair τ
  have hs := (hasSumLocallyUniformly_weierstrassZetaTail L).hasSum (x := z) |>.summable
  have he := hs.tsum_eq_add_tsum_ite (⟨1,L.ω₁_mem_lattice⟩ : L.lattice)
  rw [he]
  change (if (1:ℂ)=0 then 0 else weierstrassZetaTerm 1 z)+_ = _
  rw [if_neg (by norm_num : (1:ℂ) ≠ 0)]
  congr 1
  apply tsum_congr
  intro l
  by_cases h1 : (l:ℂ)=1
  · have h1' : l = (⟨1,L.ω₁_mem_lattice⟩ : L.lattice) := Subtype.ext h1
    simp [h1',zetaTailExceptOne]
  · by_cases h0 : (l:ℂ)=0
    · simp [h0,zetaTailExceptOne]
    · have h1' : l ≠ (⟨1,L.ω₁_mem_lattice⟩ : L.lattice) := fun h ↦ h1 (congrArg Subtype.val h)
      simp [h0,h1,h1',zetaTailExceptOne]

/-- The constant term of the genuine zeta expansion at the unit period gives
its first quasi-period, with the singular term removed before taking the limit. -/
theorem nomeQuasiPeriod_first_regularized (τ : UpperHalfPlane) :
    weierstrassQuasiPeriod (nomePeriodPair τ) ⟨1,(nomePeriodPair τ).ω₁_mem_lattice⟩ =
      3+zetaTailExceptOne (nomePeriodPair τ) 1 := by
  let L := nomePeriodPair τ
  let F : ℂ → ℂ := fun z ↦ ∑' l : L.lattice, if (l:ℂ)=0 then 0 else weierstrassZetaTerm l z
  let H : ℂ → ℂ := fun t ↦ 1/(t+1)+2+t+zetaTailExceptOne L (t+1)-F t
  let η := weierstrassQuasiPeriod L ⟨1,L.ω₁_mem_lattice⟩
  have hc : ContinuousAt H 0 := by
    have htail := (zetaTailExceptOne_analytic_one L).continuousAt
    have htail' : ContinuousAt (fun t : ℂ ↦ zetaTailExceptOne L (t+1)) 0 := by
      have h0 : ContinuousAt (zetaTailExceptOne L) (0+1) := by simpa using htail
      exact ContinuousAt.comp (f := fun t : ℂ ↦ t+1) h0 (by fun_prop)
    have hF : ContinuousAt F 0 := (analyticAt_weierstrassZetaTail_zero L).continuousAt
    have hi : ContinuousAt (fun t : ℂ ↦ 1/(t+1)) 0 :=
      continuousAt_const.div (show ContinuousAt (fun t : ℂ ↦ t+1) 0 by fun_prop) (by norm_num)
    have h2 : ContinuousAt (fun t : ℂ ↦ 1/(t+1)+2+t) 0 := (hi.add continuousAt_const).add continuousAt_id
    exact (h2.add htail').sub hF
  have he : H =ᶠ[𝓝[≠] (0:ℂ)] (fun _ ↦ η) := by
    have hU : (L.lattice:Set ℂ)ᶜ ∈ 𝓝[≠] (0:ℂ) := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with t ht ht0
      intro htl; exact ht ⟨htl,ht0⟩
    have hN : ∀ᶠ t in 𝓝[≠] (0:ℂ), t+1 ≠ 0 :=
      nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun t : ℂ ↦ t+1) 0).eventually_ne (by norm_num))
    filter_upwards [hU,self_mem_nhdsWithin,hN] with t ht ht0 ht1
    have ht0' : t ≠ 0 := ht0
    have hshift := weierstrassZeta_add_lattice L ⟨1,L.ω₁_mem_lattice⟩ ht
    have hsplit := nomeZetaTail_split_one τ (t+1)
    change weierstrassZeta L (t+1)-weierstrassZeta L t = η at hshift
    unfold weierstrassZeta at hshift
    rw [hsplit] at hshift
    have hterm : weierstrassZetaTerm 1 (t+1) = (t+1)^2/t := by simp only [weierstrassZetaTerm,one_pow,one_mul,add_sub_cancel_right]
    rw [hterm] at hshift
    have hcalc : 1/(t+1)+(t+1)^2/t+zetaTailExceptOne L (t+1)-(1/t+F t) = H t := by
      dsimp only [H]
      field_simp [ht0',ht1]
      ring
    have hshift' : 1/(t+1)+(t+1)^2/t+zetaTailExceptOne L (t+1)-(1/t+F t)=η := by
      simpa only [add_assoc] using hshift
    exact hcalc.symm.trans hshift'
  have hv : H 0 = η := (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc continuousAt_const).mp he |>.eq_of_nhds
  have hF0 : F 0=0 := weierstrassZetaTail_zero L
  have hh : H 0 = 3+zetaTailExceptOne L 1 := by dsimp [H]; rw [hF0]; norm_num
  exact hv.symm.trans hh

/-- The actual first quasi-period equals the standard weight-two Eisenstein
series. The regularized zeta sum matches its absolutely convergent presentation. -/
theorem nomeQuasiPeriod_first_eq_G2 (τ : UpperHalfPlane) :
    weierstrassQuasiPeriod (nomePeriodPair τ) ⟨1,(nomePeriodPair τ).ω₁_mem_lattice⟩ = EisensteinSeries.G2 τ := by
  classical
  let L := nomePeriodPair τ
  let e : ℤ × ℤ ≃ L.lattice := nomeLatticeIndex τ
  let F : ℤ × ℤ → ℂ := fun p ↦ EisensteinSeries.G2Term τ ![-p.1,-p.2]
  have hs : Summable F := by
    have h := EisensteinSeries.G2Term_prod_summable τ
    have he : (fun p : ℤ × ℤ ↦ (![-p.1,-p.2]:Fin 2→ℤ)) =
      (fun p : ℤ × ℤ ↦ (![p.1,p.2]:Fin 2→ℤ)) ∘ Equiv.neg (ℤ × ℤ) := rfl
    change Summable ((fun p : ℤ × ℤ ↦ EisensteinSeries.G2Term τ ![p.1,p.2]) ∘ Equiv.neg (ℤ × ℤ))
    exact (Equiv.neg (ℤ × ℤ)).summable_iff.mpr h
  have hg : EisensteinSeries.G2 τ = ∑' p : ℤ × ℤ, F p := by
    rw [EisensteinSeries.G2_eq_tsum_G2Term]
    rw [← (EisensteinSeries.G2Term_prod_summable τ).tsum_prod' (fun _ ↦ (EisensteinSeries.G2Term_prod_summable τ).prod_factor _)]
    rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
    rfl
  have h0 : F (0,0) = 1 := by simp [F,EisensteinSeries.G2Term,EisensteinSeries.δ]
  have h1 : F (0,1) = 2 := by simp [F,EisensteinSeries.G2Term,EisensteinSeries.δ]
  have hsplit := hs.tsum_eq_add_tsum_ite (0,0)
  have hs' : Summable (fun p : ℤ × ℤ ↦ if p=(0,0) then 0 else F p) := by
    apply hs.congr_cofinite
    filter_upwards [Filter.eventually_cofinite_ne (0,0)] with p hp
    simp [hp]
  have hsplit' := hs'.tsum_eq_add_tsum_ite (0,1)
  rw [nomeQuasiPeriod_first_regularized,hg,hsplit,hsplit',h0]
  simp only [show ((0:ℤ),1) ≠ (0,0) by decide,if_false,h1]
  have ht : zetaTailExceptOne L 1 =
      ∑' p : ℤ × ℤ, if p=(0,1) then 0 else if p=(0,0) then 0 else F p := by
    unfold zetaTailExceptOne
    rw [← e.tsum_eq]
    apply tsum_congr
    intro p
    have hl := nomeLatticeIndex_val τ p
    have hzero : (e p:ℂ)=0 ↔ p=(0,0) := by
      have he0 : (e (0,0):ℂ)=0 := by
        change (nomeLatticeIndex τ (0,0):ℂ)=0
        rw [nomeLatticeIndex_val]; norm_num
      constructor
      · intro hh
        apply e.injective
        exact Subtype.ext (hh.trans he0.symm)
      · rintro rfl; exact he0
    have hone : (e p:ℂ)=1 ↔ p=(0,1) := by
      have he1 : (e (0,1):ℂ)=1 := by
        change (nomeLatticeIndex τ (0,1):ℂ)=1
        rw [nomeLatticeIndex_val]; norm_num
      constructor
      · intro hh; exact e.injective (Subtype.ext (hh.trans he1.symm))
      · rintro rfl; exact he1
    by_cases hp0 : p=(0,0)
    · rw [if_pos (Or.inl (hzero.mpr hp0)),if_neg (by intro hh; rw [hp0] at hh; cases hh),if_pos hp0]
    · by_cases hp1 : p=(0,1)
      · rw [if_pos (Or.inr (hone.mpr hp1)),if_pos hp1]
      · have hl0 : (e p:ℂ)≠0 := fun hh ↦ hp0 (hzero.mp hh)
        have hl1 : (e p:ℂ)≠1 := fun hh ↦ hp1 (hone.mp hh)
        simp only [hzero,hone,hp0,hp1,false_or,if_false]
        dsimp [F,EisensteinSeries.G2Term,EisensteinSeries.δ]
        have hvec0 : (![-p.1,-p.2]:Fin 2→ℤ) ≠ ![0,0] := by
          intro hh; apply hp0; apply Prod.ext
          · have h := congrFun hh 0; simpa using h
          · have h := congrFun hh 1; simpa using h
        have hvec1 : (![-p.1,-p.2]:Fin 2→ℤ) ≠ ![0,-1] := by
          intro hh; apply hp1; apply Prod.ext
          · have h := congrFun hh 0; simpa using h
          · have h := congrFun hh 1; simp only [Matrix.cons_val_one,Matrix.cons_val_zero] at h; omega
        rw [if_neg hvec0,if_neg hvec1,add_zero]
        simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_neg]
        change weierstrassZetaTerm (e p) 1 = _
        rw [weierstrassZetaTerm,show (1:ℂ)^2=1 by norm_num]
        rw [show -(p.1:ℂ)*(τ:ℂ)+(-(p.2:ℂ)) = -(e p:ℂ) by rw [hl]; ring]
        simp only [neg_sq,one_div,mul_comm,neg_add_eq_sub]
  rw [ht]
  split_ifs with hbad
  · have hh := congrArg Prod.snd hbad
    norm_num at hh
  · ring

/-- The exact normalized formula linking the actual elliptic quasi-period to E₂. -/
theorem nomeQuasiPeriod_first_eq_E2 (τ : UpperHalfPlane) :
    weierstrassQuasiPeriod (nomePeriodPair τ) ⟨1,(nomePeriodPair τ).ω₁_mem_lattice⟩ =
      (1/3:ℂ)*(Real.pi:ℂ)^2*EisensteinSeries.E2 τ := by
  rw [nomeQuasiPeriod_first_eq_G2,EisensteinSeries.E2,Pi.smul_apply,smul_eq_mul,riemannZeta_two]
  field_simp
  ring

end Bertrand325
