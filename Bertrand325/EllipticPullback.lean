module

public import Bertrand325.EllipticAnalytic
public import Bertrand325.EllipticDifferential
public import Bertrand325.EllipticH1Basis
public import Bertrand325.EllipticFiber
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology
namespace Bertrand325

/-- Evaluation of the real affine coordinate ring at the Weierstrass point,
with the actual monic short-cubic normalization. -/
def weierstrassEval (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    EllipticAffineRing (-L.g₂/4) (-L.g₃/4) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![L.weierstrassP z,L.derivWeierstrassP z/2]) (by
    change Ideal.span {ellipticAffineEquation (-L.g₂/4) (-L.g₃/4)} ≤ RingHom.ker
      (MvPolynomial.aeval ![L.weierstrassP z,L.derivWeierstrassP z/2]).toRingHom
    apply Ideal.span_le.mpr
    intro p hp
    have hp' : p = ellipticAffineEquation (-L.g₂/4) (-L.g₃/4) := Set.mem_singleton_iff.mp hp
    subst p
    change MvPolynomial.aeval ![L.weierstrassP z,L.derivWeierstrassP z/2] _ = 0
    simp only [ellipticAffineEquation,map_sub,map_pow,map_add,map_mul,MvPolynomial.aeval_C,
      MvPolynomial.aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero,
      Algebra.algebraMap_self, RingHom.id_apply]
    linear_combination (1/4 : ℂ) * L.derivWeierstrassP_sq z hz)

@[simp] theorem weierstrassEval_X (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    weierstrassEval L z hz (ellipticX ℂ (-L.g₂/4) (-L.g₃/4)) = L.weierstrassP z := by
  unfold weierstrassEval ellipticX
  erw [Ideal.Quotient.liftₐ_apply,Ideal.Quotient.lift_mk]
  simp

@[simp] theorem weierstrassEval_Y (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    weierstrassEval L z hz (ellipticY ℂ (-L.g₂/4) (-L.g₃/4)) = L.derivWeierstrassP z/2 := by
  unfold weierstrassEval ellipticY
  erw [Ideal.Quotient.liftₐ_apply,Ideal.Quotient.lift_mk]
  simp

/-- The global complex-valued function associated to an affine regular function.
Only its values away from lattice poles are used in analytic statements. -/
def weierstrassRegularFunction (L : PeriodPair)
    (f : EllipticAffineRing (-L.g₂/4) (-L.g₃/4)) (z : ℂ) : ℂ :=
  open scoped Classical in
  if hz : z ∉ L.lattice then weierstrassEval L z hz f else 0

@[simp] theorem weierstrassRegularFunction_apply (L : PeriodPair)
    (f : EllipticAffineRing (-L.g₂/4) (-L.g₃/4)) (z : ℂ) (hz : z ∉ L.lattice) :
    weierstrassRegularFunction L f z = weierstrassEval L z hz f := by simp [weierstrassRegularFunction,hz]

/-- Away from the poles the actual regular function has the computed elliptic
vector field as its analytic derivative. This holds for every function of the
coordinate ring, not just the generators. -/
theorem weierstrassRegularFunction_hasDerivAt (L : PeriodPair)
    (f : EllipticAffineRing (-L.g₂/4) (-L.g₃/4)) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (weierstrassRegularFunction L f)
      (weierstrassEval L z hz (ellipticAffineDerivation ℂ (-L.g₂/4) (-L.g₃/4) f)) z := by
  let A := -L.g₂/4
  let B := -L.g₃/4
  let π := Ideal.Quotient.mkₐ ℂ (Ideal.span {ellipticAffineEquation A B})
  let E := ellipticAffineDerivation ℂ A B
  let ev := weierstrassEval L z hz
  let F := weierstrassRegularFunction L
  have hU : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have hX : F (ellipticX ℂ A B) =ᶠ[𝓝 z] L.weierstrassP := by
    filter_upwards [hU] with w hw
    have hw' : w ∉ L.lattice := hw
    change weierstrassRegularFunction L (ellipticX ℂ (-L.g₂/4) (-L.g₃/4)) w = _
    rw [weierstrassRegularFunction_apply L _ w hw',weierstrassEval_X]
  have hY : F (ellipticY ℂ A B) =ᶠ[𝓝 z] (fun w ↦ L.derivWeierstrassP w/2) := by
    filter_upwards [hU] with w hw
    have hw' : w ∉ L.lattice := hw
    change weierstrassRegularFunction L (ellipticY ℂ (-L.g₂/4) (-L.g₃/4)) w = _
    rw [weierstrassRegularFunction_apply L _ w hw',weierstrassEval_Y]
  have hPX : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
    have h := ((L.differentiableOn_weierstrassP z hz).differentiableAt hU).hasDerivAt
    simpa only [L.deriv_weierstrassP] using h
  have hPY : HasDerivAt (fun w ↦ L.derivWeierstrassP w/2)
      (3*L.weierstrassP z^2-L.g₂/4) z := by
    have h := ((L.differentiableOn_derivWeierstrassP z hz).differentiableAt hU).hasDerivAt.div_const 2
    rw [weierstrass_second_deriv L hz] at h
    convert h using 1
    ring
  have hDx : HasDerivAt (F (ellipticX ℂ A B)) (ev (E (ellipticX ℂ A B))) z := by
    rw [ellipticAffineDerivation_X,map_mul,map_ofNat,weierstrassEval_Y]
    convert hPX.congr_of_eventuallyEq hX using 1
    ring
  have hDy : HasDerivAt (F (ellipticY ℂ A B)) (ev (E (ellipticY ℂ A B))) z := by
    rw [ellipticAffineDerivation_Y,map_add,map_mul,map_pow,map_ofNat,weierstrassEval_X]
    rw [ev.commutes]
    convert hPY.congr_of_eventuallyEq hY using 1
    simp only [A,Algebra.algebraMap_self,RingHom.id_apply]
    ring
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span {ellipticAffineEquation A B}) f
  change HasDerivAt (F (π p)) (ev (E (π p))) z
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hconst : F (π (MvPolynomial.C c)) =ᶠ[𝓝 z] (fun _ ↦ c) := by
      filter_upwards [hU] with w hw
      have hw' : w ∉ L.lattice := hw
      change weierstrassRegularFunction L _ w = _
      rw [weierstrassRegularFunction_apply L _ w hw']
      have he : π (MvPolynomial.C c) = algebraMap ℂ (EllipticAffineRing A B) c := rfl
      rw [he,(weierstrassEval L w hw').commutes]
      rfl
    have hd : E (π (MvPolynomial.C c)) = 0 := E.map_algebraMap c
    rw [hd,map_zero]
    exact (hasDerivAt_const z c).congr_of_eventuallyEq hconst
  | add p q hp hq =>
    have he : F (π (p+q)) =ᶠ[𝓝 z] (fun w ↦ F (π p) w + F (π q) w) := by
      filter_upwards [hU] with w hw
      have hw' : w ∉ L.lattice := hw
      change weierstrassRegularFunction L _ w = weierstrassRegularFunction L _ w + weierstrassRegularFunction L _ w
      rw [weierstrassRegularFunction_apply L _ w hw',weierstrassRegularFunction_apply L _ w hw',
        weierstrassRegularFunction_apply L _ w hw',map_add,map_add]
    rw [map_add,map_add,map_add]
    exact (hp.add hq).congr_of_eventuallyEq he
  | mul_X p i hp =>
    have hi : HasDerivAt (F (π (MvPolynomial.X i))) (ev (E (π (MvPolynomial.X i)))) z := by
      fin_cases i
      · exact hDx
      · exact hDy
    have he : F (π (p*MvPolynomial.X i)) =ᶠ[𝓝 z]
        (fun w ↦ F (π p) w * F (π (MvPolynomial.X i)) w) := by
      filter_upwards [hU] with w hw
      have hw' : w ∉ L.lattice := hw
      change weierstrassRegularFunction L _ w = weierstrassRegularFunction L _ w * weierstrassRegularFunction L _ w
      rw [weierstrassRegularFunction_apply L _ w hw',weierstrassRegularFunction_apply L _ w hw',
        weierstrassRegularFunction_apply L _ w hw',map_mul,map_mul]
    rw [map_mul, E.leibniz]
    simp only [smul_eq_mul,map_add,map_mul]
    have hv (g) : F g z = ev g := weierstrassRegularFunction_apply L g z hz
    convert (hp.mul hi).congr_of_eventuallyEq he using 1
    · rw [map_mul]
    · rw [hv,hv]
      ring

/-- Pulling back a Kähler form along the actual analytic point map is the
coefficient obtained by evaluating the tangent functional. -/
def weierstrassFormPullback (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    Ω[EllipticAffineRing (-L.g₂/4) (-L.g₃/4)⁄ℂ] →ₗ[ℂ] ℂ :=
  (weierstrassEval L z hz).toLinearMap.comp
    ((ellipticFormCoord ℂ (-L.g₂/4) (-L.g₃/4)).restrictScalars ℂ)

/-- The pullback on exact forms agrees with the actual analytic derivative. -/
theorem weierstrassFormPullback_D (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice)
    (f : EllipticAffineRing (-L.g₂/4) (-L.g₃/4)) :
    weierstrassFormPullback L z hz (KaehlerDifferential.D ℂ _ f) =
      deriv (weierstrassRegularFunction L f) z := by
  change weierstrassEval L z hz (ellipticFormCoord ℂ _ _ (KaehlerDifferential.D ℂ _ f)) = _
  rw [ellipticFormCoord_D]
  exact (weierstrassRegularFunction_hasDerivAt L f hz).deriv.symm

/-- The regular invariant form pulls back to `dz` on every non-pole, including
branch points. This is derived from the actual Kähler functional, not imposed as
an additional period hypothesis. -/
theorem weierstrassFormPullback_regular (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice)
    (h2 : IsUnit (2 : ℂ)) (hD : IsUnit (4*(-L.g₂/4)^3+27*(-L.g₃/4)^2)) :
    weierstrassFormPullback L z hz (ellipticRegularForm ℂ (-L.g₂/4) (-L.g₃/4) h2 hD) = 1 := by
  change weierstrassEval L z hz (ellipticFormCoord ℂ _ _ _) = 1
  rw [ellipticFormCoord_regular,map_one]

/-- Multiplication by the x-coordinate gives the second differential `℘(z) dz`. -/
theorem weierstrassFormPullback_xregular (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice)
    (h2 : IsUnit (2 : ℂ)) (hD : IsUnit (4*(-L.g₂/4)^3+27*(-L.g₃/4)^2)) :
    weierstrassFormPullback L z hz
      (ellipticX ℂ (-L.g₂/4) (-L.g₃/4) • ellipticRegularForm ℂ (-L.g₂/4) (-L.g₃/4) h2 hD) =
        L.weierstrassP z := by
  change weierstrassEval L z hz (ellipticFormCoord ℂ _ _ _) = _
  rw [map_smul,ellipticFormCoord_regular]
  change weierstrassEval L z hz (ellipticX ℂ _ _ * 1) = _
  rw [mul_one,weierstrassEval_X]

/-- For the actual period lattice, the discriminant unit condition follows from
the previously computed modular discriminant. -/
theorem nomeEllipticDiscriminantUnit (τ : UpperHalfPlane) :
    IsUnit (4*(-(nomePeriodPair τ).g₂/4)^3+27*(-(nomePeriodPair τ).g₃/4)^2) := by
  apply isUnit_iff_ne_zero.mpr
  have h := nomePeriodCubic_discriminant_ne_zero τ
  rw [periodCubic_discriminant] at h
  have he : 4*(-(nomePeriodPair τ).g₂/4)^3+27*(-(nomePeriodPair τ).g₃/4)^2 =
      -(1/16 : ℂ)*((nomePeriodPair τ).g₂^3-27*(nomePeriodPair τ).g₃^2) := by ring
  rw [he]
  exact mul_ne_zero (by norm_num) h

/-- No extra discriminant hypotheses remain on the actual invariant differential. -/
theorem nomeWeierstrassFormPullback_regular (τ : UpperHalfPlane) {z : ℂ}
    (hz : z ∉ (nomePeriodPair τ).lattice) :
    weierstrassFormPullback (nomePeriodPair τ) z hz
      (ellipticRegularForm ℂ (-(nomePeriodPair τ).g₂/4) (-(nomePeriodPair τ).g₃/4)
        (isUnit_iff_ne_zero.mpr (by norm_num)) (nomeEllipticDiscriminantUnit τ)) = 1 :=
  weierstrassFormPullback_regular (nomePeriodPair τ) hz _ _

end Bertrand325
