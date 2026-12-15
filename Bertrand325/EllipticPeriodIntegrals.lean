module

public import Bertrand325.EllipticPullback
public import Bertrand325.EllipticZeta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology Interval
open MeasureTheory
namespace Bertrand325

/-- A straight period line in the complement of the lattice. -/
def ellipticLine (z₀ w : ℂ) (t : ℝ) : ℂ := z₀ + (t : ℂ)*w

/-- Periodicity of the evaluated actual regular function, obtained from periodicity
of both genuine Weierstrass coordinates. -/
theorem weierstrassRegularFunction_periodic (L : PeriodPair)
    (f : EllipticAffineRing (-L.g₂/4) (-L.g₃/4)) (l : L.lattice) :
    Function.Periodic (weierstrassRegularFunction L f) (l : ℂ) := by
  intro z
  by_cases hz : z ∈ L.lattice
  · have hzl : z+(l:ℂ) ∈ L.lattice := add_mem hz l.property
    simp [weierstrassRegularFunction,hz,hzl]
  · have hzl : z+(l:ℂ) ∉ L.lattice := by
      intro hh
      exact hz (by simpa using sub_mem hh l.property)
    rw [weierstrassRegularFunction_apply L _ _ hz,weierstrassRegularFunction_apply L _ _ hzl]
    have he : weierstrassEval L (z+l) hzl = weierstrassEval L z hz := by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change weierstrassEval L (z+l) hzl (ellipticX ℂ _ _) = weierstrassEval L z hz (ellipticX ℂ _ _)
        rw [weierstrassEval_X,weierstrassEval_X,L.weierstrassP_add_coe]
      · change weierstrassEval L (z+l) hzl (ellipticY ℂ _ _) = weierstrassEval L z hz (ellipticY ℂ _ _)
        rw [weierstrassEval_Y,weierstrassEval_Y,L.derivWeierstrassP_add_coe]
    rw [he]

/-- The actual pullback coefficient on a pole-free straight line. -/
def ellipticLineForm (L : PeriodPair) (z₀ w : ℂ)
    (h : ∀ t : ℝ, ellipticLine z₀ w t ∉ L.lattice)
    (ω : Ω[EllipticAffineRing (-L.g₂/4) (-L.g₃/4)⁄ℂ]) (t : ℝ) : ℂ :=
  weierstrassFormPullback L (ellipticLine z₀ w t) (h t) ω * w

/-- Chain rule on the actual pole-free period line. -/
theorem ellipticLine_exact_hasDerivAt (L : PeriodPair) (z₀ w : ℂ)
    (h : ∀ t : ℝ, ellipticLine z₀ w t ∉ L.lattice)
    (f : EllipticAffineRing (-L.g₂/4) (-L.g₃/4)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ weierstrassRegularFunction L f (ellipticLine z₀ w s))
      (ellipticLineForm L z₀ w h (KaehlerDifferential.D ℂ _ f) t) t := by
  have hline : HasDerivAt (fun s : ℂ ↦ z₀+s*w) w (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const w |>.const_add z₀
  have hF := weierstrassRegularFunction_hasDerivAt L f (h t)
  have hc := hF.comp (t : ℂ) hline
  change HasDerivAt (fun s : ℝ ↦ weierstrassRegularFunction L f (z₀+(s:ℂ)*w)) _ t
  rw [ellipticLineForm]
  rw [weierstrassFormPullback_D]
  rw [(weierstrassRegularFunction_hasDerivAt L f (h t)).deriv]
  exact hc.comp_ofReal

/-- Continuity of the pulled-back coefficient along the period line. -/
theorem ellipticLineForm_continuous (L : PeriodPair) (z₀ w : ℂ)
    (h : ∀ t : ℝ, ellipticLine z₀ w t ∉ L.lattice)
    (ω : Ω[EllipticAffineRing (-L.g₂/4) (-L.g₃/4)⁄ℂ]) :
    Continuous (ellipticLineForm L z₀ w h ω) := by
  let f := ellipticFormCoord ℂ (-L.g₂/4) (-L.g₃/4) ω
  have hc : Continuous (fun t : ℝ ↦ weierstrassRegularFunction L f (ellipticLine z₀ w t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (ellipticLine_exact_hasDerivAt L z₀ w h f t).continuousAt
  have he : ellipticLineForm L z₀ w h ω =
      (fun t : ℝ ↦ weierstrassRegularFunction L f (ellipticLine z₀ w t)*w) := by
    funext t
    rw [weierstrassRegularFunction_apply L _ _ (h t)]
    rfl
  rw [he]
  exact hc.mul_const w

/-- Integrating an actual exact Kähler differential along one lattice period gives
zero. The path is genuinely pole-free and the endpoint equality is proved. -/
theorem ellipticLine_integral_exact (L : PeriodPair) (z₀ : ℂ) (l : L.lattice)
    (h : ∀ t : ℝ, ellipticLine z₀ l t ∉ L.lattice)
    (f : EllipticAffineRing (-L.g₂/4) (-L.g₃/4)) :
    (∫ t : ℝ in 0..1, ellipticLineForm L z₀ l h (KaehlerDifferential.D ℂ _ f) t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ ellipticLine_exact_hasDerivAt L z₀ l h f t)
    ((ellipticLineForm_continuous L z₀ l h _).intervalIntegrable 0 1)]
  simp only [ellipticLine,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero]
  rw [weierstrassRegularFunction_periodic L f l,sub_self]

/-- The first-row integral is exactly the period increment. -/
theorem ellipticLine_integral_regular (L : PeriodPair) (z₀ w : ℂ)
    (h : ∀ t : ℝ, ellipticLine z₀ w t ∉ L.lattice)
    (h2 : IsUnit (2 : ℂ)) (hD : IsUnit (4*(-L.g₂/4)^3+27*(-L.g₃/4)^2)) :
    (∫ t : ℝ in 0..1, ellipticLineForm L z₀ w h
      (ellipticRegularForm ℂ (-L.g₂/4) (-L.g₃/4) h2 hD) t) = w := by
  have he (t : ℝ) : ellipticLineForm L z₀ w h
      (ellipticRegularForm ℂ (-L.g₂/4) (-L.g₃/4) h2 hD) t = w := by
    rw [ellipticLineForm,weierstrassFormPullback_regular,one_mul]
  simp [he]

/-- A genuine pole-free line parallel to the first lattice generator. -/
theorem firstPeriodLine_no_poles (L : PeriodPair) (t : ℝ) :
    ellipticLine (L.ω₂/2) L.ω₁ t ∉ L.lattice := by
  intro hm
  obtain ⟨m,n,he⟩ := L.mem_lattice.mp hm
  have hh := LinearIndependent.pair_iff.mp L.indep ((m:ℝ)-t) ((n:ℝ)-(1/2:ℝ))
    (by
      change ((m:ℝ)-t) • L.ω₁ + ((n:ℝ)-(1/2:ℝ)) • L.ω₂ = 0
      simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_intCast,
        Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      dsimp only [ellipticLine] at he
      linear_combination he)
  have hn : (n:ℝ) = 1/2 := sub_eq_zero.mp hh.2
  have hn' : (n:ℝ)*2 = 1 := by rw [hn]; norm_num
  have hi : n*2 = 1 := by exact_mod_cast hn'
  omega

/-- A genuine pole-free line parallel to the second lattice generator. -/
theorem secondPeriodLine_no_poles (L : PeriodPair) (t : ℝ) :
    ellipticLine (L.ω₁/2) L.ω₂ t ∉ L.lattice := by
  intro hm
  obtain ⟨m,n,he⟩ := L.mem_lattice.mp hm
  have hh := LinearIndependent.pair_iff.mp L.indep ((m:ℝ)-(1/2:ℝ)) ((n:ℝ)-t)
    (by
      change ((m:ℝ)-(1/2:ℝ)) • L.ω₁ + ((n:ℝ)-t) • L.ω₂ = 0
      simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_intCast,
        Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      dsimp only [ellipticLine] at he
      linear_combination he)
  have hm : (m:ℝ) = 1/2 := sub_eq_zero.mp hh.1
  have hm' : (m:ℝ)*2 = 1 := by rw [hm]; norm_num
  have hi : m*2 = 1 := by exact_mod_cast hm'
  omega

/-- Integration along a genuine pole-free period line, as a linear map on actual
Kähler forms. -/
def ellipticLineIntegral (L : PeriodPair) (z₀ w : ℂ)
    (h : ∀ t : ℝ, ellipticLine z₀ w t ∉ L.lattice) :
    Ω[EllipticAffineRing (-L.g₂/4) (-L.g₃/4)⁄ℂ] →ₗ[ℂ] ℂ where
  toFun ω := ∫ t : ℝ in 0..1, ellipticLineForm L z₀ w h ω t
  map_add' ω η := by
    have he : ellipticLineForm L z₀ w h (ω+η) =
        (fun t ↦ ellipticLineForm L z₀ w h ω t+ellipticLineForm L z₀ w h η t) := by
      funext t
      simp only [ellipticLineForm,map_add,add_mul]
    rw [he,intervalIntegral.integral_add
      ((ellipticLineForm_continuous L z₀ w h ω).intervalIntegrable 0 1)
      ((ellipticLineForm_continuous L z₀ w h η).intervalIntegrable 0 1)]
  map_smul' c ω := by
    have he : ellipticLineForm L z₀ w h (c • ω) =
        (fun t ↦ c • ellipticLineForm L z₀ w h ω t) := by
      funext t
      simp only [ellipticLineForm,map_smul,smul_eq_mul,mul_assoc]
    rw [he,intervalIntegral.integral_smul]
    rfl

/-- Integration descends to the actual degree-one quotient because exact forms
have zero period, proved by the analytic chain rule and endpoint equality. -/
def ellipticPeriodOnH1 (L : PeriodPair) (z₀ : ℂ) (l : L.lattice)
    (h : ∀ t : ℝ, ellipticLine z₀ l t ∉ L.lattice) :
    EllipticKaehlerH1 ℂ (-L.g₂/4) (-L.g₃/4) →ₗ[ℂ] ℂ :=
  (LinearMap.range (KaehlerDifferential.D ℂ (EllipticAffineRing (-L.g₂/4) (-L.g₃/4))).toLinearMap).liftQ
    (ellipticLineIntegral L z₀ l h) (by
      rintro ω ⟨f,rfl⟩
      rw [LinearMap.mem_ker]
      exact ellipticLine_integral_exact L z₀ l h f)

@[simp] theorem ellipticPeriodOnH1_mk (L : PeriodPair) (z₀ : ℂ) (l : L.lattice)
    (h : ∀ t : ℝ, ellipticLine z₀ l t ∉ L.lattice)
    (ω : Ω[EllipticAffineRing (-L.g₂/4) (-L.g₃/4)⁄ℂ]) :
    ellipticPeriodOnH1 L z₀ l h (Submodule.Quotient.mk ω) =
      ∫ t : ℝ in 0..1, ellipticLineForm L z₀ l h ω t := rfl

/-- The actual two-period pairing, using the two explicit pole-free paths. -/
def ellipticTwoPeriods (L : PeriodPair) : EllipticKaehlerH1 ℂ (-L.g₂/4) (-L.g₃/4) →ₗ[ℂ] ℂ × ℂ :=
  (ellipticPeriodOnH1 L (L.ω₂/2) ⟨L.ω₁,L.ω₁_mem_lattice⟩ (firstPeriodLine_no_poles L)).prod
    (ellipticPeriodOnH1 L (L.ω₁/2) ⟨L.ω₂,L.ω₂_mem_lattice⟩ (secondPeriodLine_no_poles L))

/-- The first row of the genuine two-period pairing is the actual lattice basis. -/
theorem ellipticTwoPeriods_regular (L : PeriodPair)
    (h2 : IsUnit (2 : ℂ)) (hD : IsUnit (4*(-L.g₂/4)^3+27*(-L.g₃/4)^2)) :
    ellipticTwoPeriods L (Submodule.Quotient.mk (ellipticRegularForm ℂ (-L.g₂/4) (-L.g₃/4) h2 hD)) =
      (L.ω₁,L.ω₂) := by
  change (ellipticPeriodOnH1 L _ _ _ (Submodule.Quotient.mk _),
    ellipticPeriodOnH1 L _ _ _ (Submodule.Quotient.mk _)) = _
  rw [ellipticPeriodOnH1_mk,ellipticPeriodOnH1_mk,ellipticLine_integral_regular,
    ellipticLine_integral_regular]

/-- In the actual nome normalization the first row is `(1,τ)`, without any period
matrix entry supplied as an additional hypothesis. -/
theorem nomeEllipticTwoPeriods_regular (τ : UpperHalfPlane) :
    ellipticTwoPeriods (nomePeriodPair τ)
      (Submodule.Quotient.mk (ellipticRegularForm ℂ (-(nomePeriodPair τ).g₂/4) (-(nomePeriodPair τ).g₃/4)
        (isUnit_iff_ne_zero.mpr (by norm_num)) (nomeEllipticDiscriminantUnit τ))) = (1,(τ:ℂ)) :=
  ellipticTwoPeriods_regular (nomePeriodPair τ) _ _

/-- Integration of the actual second differential is minus the true zeta
quasi-period. This computes the second row on real pole-free period paths. -/
theorem ellipticLine_integral_xregular (L : PeriodPair) (z₀ : ℂ) (l : L.lattice)
    (h : ∀ t : ℝ, ellipticLine z₀ l t ∉ L.lattice)
    (h2 : IsUnit (2 : ℂ)) (hD : IsUnit (4*(-L.g₂/4)^3+27*(-L.g₃/4)^2)) :
    (∫ t : ℝ in 0..1, ellipticLineForm L z₀ l h
      (ellipticX ℂ (-L.g₂/4) (-L.g₃/4) • ellipticRegularForm ℂ (-L.g₂/4) (-L.g₃/4) h2 hD) t) =
      -weierstrassQuasiPeriod L l := by
  have ht (t : ℝ) : HasDerivAt (fun s : ℝ ↦ -weierstrassZeta L (ellipticLine z₀ l s))
      (ellipticLineForm L z₀ l h
        (ellipticX ℂ (-L.g₂/4) (-L.g₃/4) • ellipticRegularForm ℂ (-L.g₂/4) (-L.g₃/4) h2 hD) t) t := by
    have hc : HasDerivAt (fun s : ℂ ↦ z₀+s*(l:ℂ)) (l:ℂ) (t:ℂ) := by
      simpa using (hasDerivAt_id (t:ℂ)).mul_const (l:ℂ) |>.const_add z₀
    have hh := ((weierstrassZeta_hasDerivAt L (h t)).comp (t:ℂ) hc).comp_ofReal.neg
    change HasDerivAt (fun s : ℝ ↦ -weierstrassZeta L (z₀+(s:ℂ)*(l:ℂ))) _ t
    rw [ellipticLineForm,weierstrassFormPullback_xregular]
    have hh' : HasDerivAt (fun s : ℝ ↦ -weierstrassZeta L (z₀+(s:ℂ)*(l:ℂ)))
        (-(-L.weierstrassP (ellipticLine z₀ l t)*(l:ℂ))) t := hh
    convert hh' using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ ht t)
    ((ellipticLineForm_continuous L z₀ l h _).intervalIntegrable 0 1)]
  simp only [ellipticLine,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero]
  have he := weierstrassZeta_add_lattice L l (by simpa [ellipticLine] using h 0)
  linear_combination -he

/-- The two actual quasi-periods are the second row of the genuine H1 pairing. -/
theorem ellipticTwoPeriods_neg_xregular (L : PeriodPair)
    (h2 : IsUnit (2 : ℂ)) (hD : IsUnit (4*(-L.g₂/4)^3+27*(-L.g₃/4)^2)) :
    ellipticTwoPeriods L (Submodule.Quotient.mk
      (-(ellipticX ℂ (-L.g₂/4) (-L.g₃/4) • ellipticRegularForm ℂ (-L.g₂/4) (-L.g₃/4) h2 hD))) =
      (weierstrassQuasiPeriod L ⟨L.ω₁,L.ω₁_mem_lattice⟩,
        weierstrassQuasiPeriod L ⟨L.ω₂,L.ω₂_mem_lattice⟩) := by
  have hn : (Submodule.Quotient.mk
      (-(ellipticX ℂ (-L.g₂/4) (-L.g₃/4) • ellipticRegularForm ℂ (-L.g₂/4) (-L.g₃/4) h2 hD)) :
        EllipticKaehlerH1 ℂ (-L.g₂/4) (-L.g₃/4)) =
      -Submodule.Quotient.mk (ellipticX ℂ (-L.g₂/4) (-L.g₃/4) •
        ellipticRegularForm ℂ (-L.g₂/4) (-L.g₃/4) h2 hD) := rfl
  rw [hn,map_neg]
  change -(ellipticPeriodOnH1 L _ _ _ (Submodule.Quotient.mk _),
    ellipticPeriodOnH1 L _ _ _ (Submodule.Quotient.mk _)) = _
  rw [ellipticPeriodOnH1_mk,ellipticPeriodOnH1_mk,ellipticLine_integral_xregular,
    ellipticLine_integral_xregular]
  simp

/-- The actual H1 basis and the real period integrals give the whole comparison
matrix, including both rows, without assuming its determinant is nonzero. -/
theorem ellipticTwoPeriods_basis (L : PeriodPair)
    (h2 : IsUnit (2 : ℂ)) (hD : IsUnit (4*(-L.g₂/4)^3+27*(-L.g₃/4)^2)) (c d : ℂ) :
    ellipticTwoPeriods L (ellipticKaehlerBasisMap ℂ (-L.g₂/4) (-L.g₃/4) h2 hD (c,d)) =
      (c*L.ω₁+d*weierstrassQuasiPeriod L ⟨L.ω₁,L.ω₁_mem_lattice⟩,
        c*L.ω₂+d*weierstrassQuasiPeriod L ⟨L.ω₂,L.ω₂_mem_lattice⟩) := by
  let ω := ellipticRegularForm ℂ (-L.g₂/4) (-L.g₃/4) h2 hD
  let ξ := ellipticX ℂ (-L.g₂/4) (-L.g₃/4) • ω
  have he : ellipticKaehlerBasisMap ℂ (-L.g₂/4) (-L.g₃/4) h2 hD (c,d) =
      c • (Submodule.Quotient.mk ω : EllipticKaehlerH1 ℂ (-L.g₂/4) (-L.g₃/4))+
        d • (Submodule.Quotient.mk (-ξ)) := by
    change Submodule.Quotient.mk (c • ω-d • ξ) = _
    have heq : c • ω-d • ξ = c • ω+d • (-ξ) := by rw [smul_neg,sub_eq_add_neg]
    rw [heq]
    rfl
  rw [he,map_add,map_smul,map_smul,ellipticTwoPeriods_regular,ellipticTwoPeriods_neg_xregular]
  rfl

end Bertrand325
