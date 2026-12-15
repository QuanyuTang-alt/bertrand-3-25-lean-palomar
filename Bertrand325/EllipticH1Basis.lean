module

public import Bertrand325.EllipticDifferential
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

variable (K : Type*) [CommRing K] [IsDomain K] [CharZero K] [Algebra ℚ K] (A B : K)

/-- The same short Weierstrass curve in the standard affine coordinate-ring API. -/
def shortWeierstrass : WeierstrassCurve.Affine K := ⟨0,0,0,A,B⟩

/-- The genuine map from the two-variable quotient to mathlib's monic
quadratic presentation of the same affine curve. -/
def ellipticToStandard : EllipticAffineRing A B →ₐ[K] (shortWeierstrass K A B).CoordinateRing := by
  let W := shortWeierstrass K A B
  let m := WeierstrassCurve.Affine.CoordinateRing.mk W
  let x := m (Polynomial.C Polynomial.X)
  let y := m Polynomial.X
  refine Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![x,y]) ?_
  change Ideal.span {ellipticAffineEquation A B} ≤ RingHom.ker (MvPolynomial.aeval ![x,y]).toRingHom
  apply Ideal.span_le.mpr
  intro p hp
  have hp' : p = ellipticAffineEquation A B := Set.mem_singleton_iff.mp hp
  subst p
  change MvPolynomial.aeval ![x,y] (ellipticAffineEquation A B) = 0
  simp only [ellipticAffineEquation,map_sub,map_pow,map_add,map_mul,MvPolynomial.aeval_C,
    MvPolynomial.aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h : AdjoinRoot.mk W.polynomial W.polynomial = 0 := AdjoinRoot.mk_self
  have hW : W.polynomial = Polynomial.X^2 -
      Polynomial.C (Polynomial.X^3 + Polynomial.C A*Polynomial.X + Polynomial.C B) := by
    simp [W,shortWeierstrass,WeierstrassCurve.Affine.polynomial]
  have h' : m (Polynomial.X^2 - Polynomial.C (Polynomial.X^3 + Polynomial.C A*Polynomial.X + Polynomial.C B)) = 0 := by
    rw [← hW]
    exact h
  simp only [map_sub,map_pow,map_add,map_mul] at h'
  exact h'

omit [IsDomain K] [CharZero K] [Algebra ℚ K] in
@[simp] theorem ellipticToStandard_X :
    ellipticToStandard K A B (ellipticX K A B) =
      WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass K A B) (Polynomial.C Polynomial.X) := by
  unfold ellipticToStandard ellipticX
  erw [Ideal.Quotient.liftₐ_apply,Ideal.Quotient.lift_mk]
  simp

omit [IsDomain K] [CharZero K] [Algebra ℚ K] in
@[simp] theorem ellipticToStandard_Y :
    ellipticToStandard K A B (ellipticY K A B) =
      WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass K A B) Polynomial.X := by
  unfold ellipticToStandard ellipticY
  erw [Ideal.Quotient.liftₐ_apply,Ideal.Quotient.lift_mk]
  simp

omit [IsDomain K] [CharZero K] [Algebra ℚ K] in
/-- Polynomial evaluation agrees with the standard polynomial subring, for all
polynomials, not just the displayed generators. -/
theorem ellipticToStandard_polynomial (p : Polynomial K) :
    ellipticToStandard K A B (ellipticPolynomialEval K A B p) =
      WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass K A B) (Polynomial.C p) := by
  let e := ellipticToStandard K A B
  let m := WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass K A B)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [ellipticPolynomialEval,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
      ellipticToStandard_X]
    rw [(ellipticToStandard K A B).commutes]
    rfl

/-- Independence of the actual polynomial coordinates `1,y` in our quotient,
proved by mapping to the standard monic presentation and its power basis. -/
theorem ellipticAffine_polynomial_independent {p q : Polynomial K}
    (h : ellipticPolynomialEval K A B p +
      ellipticPolynomialEval K A B q * ellipticY K A B = 0) : p = 0 ∧ q = 0 := by
  have he := congrArg (ellipticToStandard K A B) h
  rw [map_add,map_mul,map_zero,ellipticToStandard_polynomial,ellipticToStandard_polynomial,
    ellipticToStandard_Y] at he
  let W := shortWeierstrass K A B
  apply WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero (W' := W)
  rw [WeierstrassCurve.Affine.CoordinateRing.smul,WeierstrassCurve.Affine.CoordinateRing.smul,
    mul_one]
  exact he

/-- The polynomial subring really embeds in the actual affine coordinate ring. -/
theorem ellipticPolynomialEval_injective : Function.Injective (ellipticPolynomialEval K A B) := by
  intro p q h
  have hh : ellipticPolynomialEval K A B (p-q) +
      ellipticPolynomialEval K A B 0 * ellipticY K A B = 0 := by rw [map_sub,map_zero]; simp [h]
  exact sub_eq_zero.mp (ellipticAffine_polynomial_independent K A B hh).1

/-- The actual affine degree-one quotient, in the two proposed basis classes. -/
def ellipticAffineH1BasisMap : (K × K) →ₗ[K] EllipticAffineH1 K A B :=
  (LinearMap.range (ellipticAffineDerivation K A B).toLinearMap).mkQ.comp
    ((Algebra.linearMap K (EllipticAffineRing A B)).comp (LinearMap.fst K K K) +
      (LinearMap.mulRight K (ellipticX K A B)).comp
        ((Algebra.linearMap K (EllipticAffineRing A B)).comp (LinearMap.snd K K K)))

/-- Independence of the two actual cohomology classes. Both the polynomial normal
form and the coordinate-ring power basis are consumed in the proof. -/
theorem ellipticAffineH1BasisMap_injective : Function.Injective (ellipticAffineH1BasisMap K A B) := by
  let e := ellipticPolynomialEval K A B
  let E := ellipticAffineDerivation K A B
  let y := ellipticY K A B
  let x := ellipticX K A B
  intro u v h
  change Submodule.Quotient.mk (algebraMap K (EllipticAffineRing A B) u.1 +
    algebraMap K (EllipticAffineRing A B) u.2 * x) =
    (Submodule.Quotient.mk (algebraMap K (EllipticAffineRing A B) v.1 +
    algebraMap K (EllipticAffineRing A B) v.2 * x) : EllipticAffineH1 K A B) at h
  obtain ⟨g,hg⟩ := (Submodule.Quotient.eq _).mp h
  obtain ⟨p,q,hgform⟩ := ellipticAffine_normalForm K A B g
  have hde : E g = e (ellipticExactOdd K A B q) +
      e (Polynomial.C 2 * p.derivative) * y := by
    rw [hgform,map_add,ellipticExactOdd_realization_field,ellipticPolynomialEval_derivation]
    simp only [map_mul,e,y,ellipticPolynomialEval,map_ofNat]
    ring
  let r := Polynomial.C (u.1-v.1) + Polynomial.X * Polynomial.C (u.2-v.2)
  have her : e r = (algebraMap K (EllipticAffineRing A B) u.1 +
    algebraMap K (EllipticAffineRing A B) u.2*x) -
    (algebraMap K (EllipticAffineRing A B) v.1 + algebraMap K (EllipticAffineRing A B) v.2*x) := by
    simp only [e,r,ellipticPolynomialEval,map_add,map_mul,map_sub,Polynomial.aeval_C,Polynomial.aeval_X]
    ring
  have hind : e (ellipticExactOdd K A B q - r) +
      e (Polynomial.C 2 * p.derivative) * y = 0 := by
    rw [map_sub,her]
    linear_combination hde.symm.trans hg
  have heq : ellipticExactOdd K A B q = r :=
    sub_eq_zero.mp (ellipticAffine_polynomial_independent K A B hind).1
  have hlow : r.natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le (by simp)
    exact (Polynomial.natDegree_mul_le (p := Polynomial.X) (q := Polynomial.C (u.2-v.2))).trans (by simp)
  have hq : q = 0 := by
    by_contra hh
    have hd := ellipticExactOdd_leading K A B hh
    rw [heq] at hd
    omega
  rw [hq,map_zero] at heq
  have hc := congrArg (fun p : Polynomial K ↦ p.coeff 0) heq
  have hd := congrArg (fun p : Polynomial K ↦ p.coeff 1) heq
  apply Prod.ext
  · exact sub_eq_zero.mp (by simpa [r] using hc.symm)
  · exact sub_eq_zero.mp (by simpa [r] using hd.symm)

/-- The two actual basis classes span the whole quotient. -/
theorem ellipticAffineH1BasisMap_surjective : Function.Surjective (ellipticAffineH1BasisMap K A B) := by
  intro x
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨g,c,d,hf⟩ := ellipticAffine_derivation_reduce K A B f
  refine ⟨(c,d),?_⟩
  change Submodule.Quotient.mk (algebraMap K (EllipticAffineRing A B) c +
    algebraMap K (EllipticAffineRing A B) d * ellipticX K A B) =
    (Submodule.Quotient.mk f : EllipticAffineH1 K A B)
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨-g,?_⟩
  rw [map_neg,hf]
  abel

/-- The complete two-dimensional computation of the actual global affine
algebraic differential quotient. No geometric comparison is assumed. -/
def ellipticAffineH1BasisEquiv : (K × K) ≃ₗ[K] EllipticAffineH1 K A B :=
  LinearEquiv.ofBijective (ellipticAffineH1BasisMap K A B)
    ⟨ellipticAffineH1BasisMap_injective K A B,ellipticAffineH1BasisMap_surjective K A B⟩

theorem ellipticAffineH1_finrank : Module.finrank K (EllipticAffineH1 K A B) = 2 := by
  rw [← (ellipticAffineH1BasisEquiv K A B).finrank_eq]
  simp

section KaehlerBasis
variable (h2 : IsUnit (2 : K)) (hD : IsUnit (4*A^3+27*B^2))

/-- Coordinates of actual Kähler forms induce an equivalence between the two
actual global de Rham quotients. Exact forms map to the actual tangent derivation. -/
def ellipticKaehlerH1Equiv : EllipticKaehlerH1 K A B ≃ₗ[K] EllipticAffineH1 K A B := by
  let S := EllipticAffineRing A B
  let e := (ellipticFormEquiv K A B h2 hD).restrictScalars K
  let Q := (LinearMap.range (ellipticAffineDerivation K A B).toLinearMap).mkQ
  let f := Q.comp e.toLinearMap
  have hker : LinearMap.ker f = LinearMap.range (KaehlerDifferential.D K S).toLinearMap := by
    ext ω
    rw [LinearMap.mem_ker]
    change Q (e ω) = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨g,hg⟩
      refine ⟨g,e.injective ?_⟩
      change ellipticFormCoord K A B (KaehlerDifferential.D K S g) = e ω
      rw [ellipticFormCoord_D]
      exact hg
    · rintro ⟨g,rfl⟩
      exact ⟨g,(ellipticFormCoord_D K A B g).symm⟩
  have hsurj : Function.Surjective f := (Submodule.mkQ_surjective _).comp e.surjective
  exact ((LinearMap.range (KaehlerDifferential.D K S).toLinearMap).quotEquivOfEq
    (LinearMap.ker f) hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

/-- The actual H1 equivalence evaluates each quotient representative by its
regular differential coefficient. -/
@[simp] theorem ellipticKaehlerH1Equiv_mk (ω : Ω[EllipticAffineRing A B⁄K]) :
    ellipticKaehlerH1Equiv K A B h2 hD (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk (ellipticFormCoord K A B ω) := by
  unfold ellipticKaehlerH1Equiv
  simp only [LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk]
  erw [LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- Exact coordinate basis map on the true Kähler H1, with the source's sign
choice for its second cohomology class. -/
def ellipticKaehlerBasisMap : K × K →ₗ[K] EllipticKaehlerH1 K A B :=
  (LinearMap.range (KaehlerDifferential.D K (EllipticAffineRing A B)).toLinearMap).mkQ.comp
    (((LinearMap.fst K K K).smulRight (ellipticRegularForm K A B h2 hD)) -
      ((LinearMap.snd K K K).smulRight
        (ellipticX K A B • ellipticRegularForm K A B h2 hD)))

/-- The exact actual Kähler cohomology classes `(ω,-xω)` are a basis. No
nondegenerate analytic comparison matrix is assumed to prove this. -/
theorem ellipticKaehlerBasisMap_bijective : Function.Bijective (ellipticKaehlerBasisMap K A B h2 hD) := by
  let e := ellipticKaehlerH1Equiv K A B h2 hD
  let N : (K × K) ≃ₗ[K] K × K := (LinearEquiv.refl K K).prodCongr (LinearEquiv.neg K)
  have he : e.toLinearMap.comp (ellipticKaehlerBasisMap K A B h2 hD) =
      (ellipticAffineH1BasisMap K A B).comp N.toLinearMap := by
    apply LinearMap.ext
    intro u
    change e (Submodule.Quotient.mk _) = _
    rw [ellipticKaehlerH1Equiv_mk]
    change Submodule.Quotient.mk (ellipticFormCoord K A B
      (u.1 • ellipticRegularForm K A B h2 hD-u.2 • (ellipticX K A B • ellipticRegularForm K A B h2 hD))) = _
    rw [map_sub]
    have hcs (c : K) (ω : Ω[EllipticAffineRing A B⁄K]) :
        ellipticFormCoord K A B (c • ω) = c • ellipticFormCoord K A B ω :=
      ((ellipticFormCoord K A B).restrictScalars K).map_smul c ω
    rw [hcs,hcs,map_smul,ellipticFormCoord_regular]
    change Submodule.Quotient.mk (u.1 • (1:EllipticAffineRing A B)-u.2 • (ellipticX K A B*1)) =
      Submodule.Quotient.mk (algebraMap K (EllipticAffineRing A B) u.1+
        algebraMap K (EllipticAffineRing A B) (-u.2)*ellipticX K A B)
    apply congrArg Submodule.Quotient.mk
    have hs (c : K) (x : EllipticAffineRing A B) : c • x = algebraMap K (EllipticAffineRing A B) c * x :=
      Algebra.smul_def c x
    rw [hs,hs,mul_one,mul_one,map_neg]
    ring
  have hbij : Function.Bijective (e ∘ ellipticKaehlerBasisMap K A B h2 hD) := by
    rw [show e ∘ ellipticKaehlerBasisMap K A B h2 hD =
      ellipticAffineH1BasisMap K A B ∘ N from funext (DFunLike.congr_fun he)]
    exact (ellipticAffineH1BasisEquiv K A B).bijective.comp N.bijective
  exact ⟨hbij.1.of_comp,fun v ↦ by
    obtain ⟨u,hu⟩ := hbij.2 (e v)
    exact ⟨u,e.injective hu⟩⟩

/-- The real source-sign basis equivalence for the actual Kähler H1. -/
def ellipticKaehlerBasisEquiv : (K × K) ≃ₗ[K] EllipticKaehlerH1 K A B :=
  LinearEquiv.ofBijective (ellipticKaehlerBasisMap K A B h2 hD)
    (ellipticKaehlerBasisMap_bijective K A B h2 hD)

include h2 hD in
theorem ellipticKaehlerH1_finrank : Module.finrank K (EllipticKaehlerH1 K A B) = 2 :=
  (ellipticKaehlerH1Equiv K A B h2 hD).finrank_eq.trans (ellipticAffineH1_finrank K A B)

end KaehlerBasis

end Bertrand325
