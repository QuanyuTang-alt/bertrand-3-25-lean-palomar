module

public import Bertrand325.WeierstrassChartCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
public import Bertrand325.EllipticInfinityChart
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Logic.Equiv.Fin.Basic
public import Bertrand325.WeierstrassProjectiveScheme
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial

@[expose] public noncomputable section
-- BEGIN BertrandWeierstrassChartCover.lean
namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence
open MvPolynomial
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

/-- The two charts Z≠0 and Y≠0 cover the projective cubic. If both
coordinates failed to be units at a point, the cubic equation in the
stalk would force the third coordinate to fail as well. -/
theorem weierstrassChart_pair_cover (a b : R)
    (I : (weierstrassProjectivePlane R).IdealSheafData)
    (hI : ∀ x, I.stalk x = Ideal.span {PSpace.poly (weierstrassHomogeneousEquation a b) x}) :
    (I.subschemeι ⁻¹ᵁ PSpace.relChart (Sp R) (2 : Fin 3)) ⊔
      (I.subschemeι ⁻¹ᵁ PSpace.relChart (Sp R) (1 : Fin 3)) = ⊤ := by
  apply top_unique
  intro p _
  rw [TopologicalSpace.Opens.mem_sup]
  let t := I.subschemeι p
  change t ∈ PSpace.relChart (Sp R) (2 : Fin 3) ∨
    t ∈ PSpace.relChart (Sp R) (1 : Fin 3)
  by_contra hn
  let M := IsLocalRing.maximalIdeal ((weierstrassProjectivePlane R).Os t)
  let x := PSpace.relX (Sp R) (0 : Fin 3) t
  let y := PSpace.relX (Sp R) (1 : Fin 3) t
  let z := PSpace.relX (Sp R) (2 : Fin 3) t
  let A := (prod.fst : weierstrassProjectivePlane R ⟶ Sp R).spCoord a t
  let B := (prod.fst : weierstrassProjectivePlane R ⟶ Sp R).spCoord b t
  have hsupport : t ∈ I.support := by
    change I.subschemeι p ∈ I.support
    exact I.range_subschemeι.le ⟨p, rfl⟩
  have hpol : PSpace.poly (weierstrassHomogeneousEquation a b) t ∈ M := by
    apply (I.mem_support_iff_stalk_le.mp hsupport)
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hz : z ∈ M := by
    by_contra h
    exact hn (Or.inl ((PSpace.isUnit_relX (Sp R) 2 t).mp
      (IsLocalRing.notMem_maximalIdeal.mp h)))
  have hy : y ∈ M := by
    by_contra h
    exact hn (Or.inr ((PSpace.isUnit_relX (Sp R) 1 t).mp
      (IsLocalRing.notMem_maximalIdeal.mp h)))
  have hformula :
      PSpace.poly (weierstrassHomogeneousEquation a b) t =
        y ^ 2 * z - x ^ 3 - A * x * z ^ 2 - B * z ^ 3 := by
    simp only [weierstrassHomogeneousEquation, map_sub, map_mul, map_pow,
      PSpace.poly_X, PSpace.poly_C, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      x, y, z, A, B]
  have hx3 : x ^ 3 ∈ M := by
    have h : x ^ 3 = y ^ 2 * z - A * x * z ^ 2 - B * z ^ 3 -
        PSpace.poly (weierstrassHomogeneousEquation a b) t := by
      rw [hformula]
      ring
    rw [h]
    refine M.sub_mem (M.sub_mem (M.sub_mem (M.mul_mem_left _ hz) ?_) ?_) hpol
    · exact M.mul_mem_left _ (M.pow_mem_of_mem hz 2 (by decide))
    · exact M.mul_mem_left _ (M.pow_mem_of_mem hz 3 (by decide))
  have hx : x ∈ M := (show M.IsPrime from inferInstance).mem_of_pow_mem 3 hx3
  obtain ⟨i, hi⟩ := PSpace.exists_mem_relChart (Sp R) t
  fin_cases i
  · exact (IsLocalRing.notMem_maximalIdeal.mpr ((PSpace.isUnit_relX (Sp R) 0 t).mpr hi)) hx
  · exact (IsLocalRing.notMem_maximalIdeal.mpr ((PSpace.isUnit_relX (Sp R) 1 t).mpr hi)) hy
  · exact (IsLocalRing.notMem_maximalIdeal.mpr ((PSpace.isUnit_relX (Sp R) 2 t).mpr hi)) hz

end Bertrand325


-- BEGIN BertrandWeierstrassChartStructure.lean
namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open MvPolynomial
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion into the ambient projective plane, in the canonical chart coordinates. -/
theorem weierstrassChartInclusion_comp_ambient
    (I : (weierstrassProjectivePlane R).IdealSheafData)
    (i : Fin 3) (q : MvPolynomial (Fin 2) R)
    (h : I.ideal (weierstrassPlaneChart R i) =
      Ideal.span {weierstrassChartCoordinates R i q}) :
    weierstrassChartInclusion I i q h ≫ I.subschemeι =
      (weierstrassChartSpectrumIso I i q h).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫
          (weierstrassPlaneChart R i).2.fromSpec := by
  rw [weierstrassChartInclusion, Category.assoc,
    I.subschemeCover_map_subschemeι, I.glueDataObjι_ι]

set_option backward.isDefEq.respectTransparency false in
/-- Pullbacks of ambient principal opens in a chart are computed by
reducing the chart equation. -/
theorem weierstrassChartInclusion_preimage_basicOpen
    (I : (weierstrassProjectivePlane R).IdealSheafData)
    (i : Fin 3) (q f : MvPolynomial (Fin 2) R)
    (h : I.ideal (weierstrassPlaneChart R i) =
      Ideal.span {weierstrassChartCoordinates R i q}) :
    (weierstrassChartInclusion I i q h ≫ I.subschemeι) ⁻¹ᵁ
        (weierstrassProjectivePlane R).basicOpen (weierstrassChartCoordinates R i f) =
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Ideal.span {q}) f) := by
  let U := weierstrassPlaneChart R i
  let e := weierstrassChartCoordinates R i
  let e' := Ideal.quotientEquiv (Ideal.span {q}) (I.ideal U) e (by
    change I.ideal U = (Ideal.span {q}).map e.toRingHom
    rw [h, Ideal.map_span, Set.image_singleton]
    rfl)
  have hspec : (weierstrassChartSpectrumIso I i q h).hom =
      Spec.map e'.toCommRingCatIso.inv := rfl
  rw [weierstrassChartInclusion_comp_ambient, Scheme.Hom.comp_preimage,
    Scheme.Hom.comp_preimage, U.2.fromSpec_preimage_basicOpen, hspec,
    SpecMap_preimage_basicOpen, SpecMap_preimage_basicOpen]
  congr 1
  change e'.symm (Ideal.Quotient.mk (I.ideal U) (e f)) = Ideal.Quotient.mk _ f
  rw [Ideal.quotientEquiv_symm_mk, e.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The chart coordinates identify the affine open schemes over the
coefficient scheme, including their structural morphisms. -/
theorem weierstrassChartInclusion_over (I : (weierstrassProjectivePlane R).IdealSheafData)
    (i : Fin 3) (q : MvPolynomial (Fin 2) R)
    (h : I.ideal (weierstrassPlaneChart R i) =
      Ideal.span {weierstrassChartCoordinates R i q}) :
    weierstrassChartInclusion I i q h ≫ I.subschemeι ≫ prod.fst =
      Sp.map (algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span {q})) := by
  let U := weierstrassPlaneChart R i
  let π : weierstrassProjectivePlane R ⟶ Sp R := prod.fst
  let e := weierstrassChartCoordinates R i
  let e' := Ideal.quotientEquiv (Ideal.span {q}) (I.ideal U) e (by
    change I.ideal U = (Ideal.span {q}).map e.toRingHom
    rw [h, Ideal.map_span, Set.image_singleton]
    rfl)
  have hspec : (weierstrassChartSpectrumIso I i q h).hom =
      Spec.map e'.toCommRingCatIso.inv := rfl
  have hover : U.2.fromSpec ≫ π =
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ π.appLE ⊤ U.1 le_top) := by
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_top (Sp R)) U.2 le_top).symm
  rw [← Category.assoc, weierstrassChartInclusion_comp_ambient, hspec]
  change Spec.map e'.toCommRingCatIso.inv ≫
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ U.2.fromSpec) ≫ π =
    Sp.map (algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span {q}))
  simp only [Category.assoc, hover, ← Spec.map_comp]
  unfold Sp.map
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  have hr : e (C r) = π.appLE ⊤ U.1 le_top (Sp.global r) := by
    exact (weierstrassChartCoordinates_C i r).trans (PSpace.chartPoly_C i r)
  change e'.symm (Ideal.Quotient.mk (I.ideal U) (π.appLE ⊤ U.1 le_top (Sp.global r))) =
    Ideal.Quotient.mk _ (C r)
  rw [← hr, Ideal.quotientEquiv_symm_mk, e.symm_apply_apply]

end Bertrand325


-- BEGIN BertrandWeierstrassInfinityLocal.lean
namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry Polynomial

variable {R : Type} [CommRing R]

/-- View the chart variables x,z as iterated polynomial variables, with z the outer one. -/
def weierstrassInfinityCoordinates (R : Type) [CommRing R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] (R[X])[X] :=
  (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans
    ((MvPolynomial.finSuccEquiv R 1).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1))))

@[simp] theorem weierstrassInfinityCoordinates_x :
    weierstrassInfinityCoordinates R (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  have h : Equiv.swap (0 : Fin 2) 1 0 = Fin.succ (0 : Fin 1) := by decide
  simp only [weierstrassInfinityCoordinates, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, h, MvPolynomial.finSuccEquiv_X_succ, Polynomial.coe_mapAlgEquiv,
    Polynomial.map_C]
  change Polynomial.C (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X)
    (MvPolynomial.X (0 : Fin 1))) = _
  rw [MvPolynomial.eval₂_X]

@[simp] theorem weierstrassInfinityCoordinates_z :
    weierstrassInfinityCoordinates R (MvPolynomial.X 1) = Polynomial.X := by
  have h : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
  simp only [weierstrassInfinityCoordinates, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, h, MvPolynomial.finSuccEquiv_X_zero, Polynomial.coe_mapAlgEquiv,
    Polynomial.map_X]

@[simp] theorem weierstrassInfinityCoordinates_C (r : R) :
    weierstrassInfinityCoordinates R (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) :=
  (weierstrassInfinityCoordinates R).commutes r

theorem weierstrassInfinityCoordinates_equation (a b : R) :
    weierstrassInfinityCoordinates R (weierstrassInfinityChartEquation a b) =
      ellipticInfinityEquation a b := by
  simp only [weierstrassInfinityChartEquation, map_sub, map_mul, map_pow,
    weierstrassInfinityCoordinates_x, weierstrassInfinityCoordinates_z,
    weierstrassInfinityCoordinates_C, ellipticInfinityEquation, ellipticInfinityFactor]
  ring

abbrev WeierstrassInfinityAdjoinRoot (a b : R) := AdjoinRoot (ellipticInfinityEquation a b)

/-- The actual Y=1 chart's bivariate quotient is the one-polynomial root algebra. -/
def weierstrassInfinityChartRingEquiv (a b : R) :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {weierstrassInfinityChartEquation a b}) ≃+*
      WeierstrassInfinityAdjoinRoot a b :=
  Ideal.quotientEquiv _ _ (weierstrassInfinityCoordinates R).toRingEquiv (by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun p : (R[X])[X] => Ideal.span {p})
      (weierstrassInfinityCoordinates_equation a b).symm)

/-- The element inverted in the étale neighborhood of the point at infinity. -/
abbrev weierstrassInfinityLocalizingElement (a b : R) : WeierstrassInfinityAdjoinRoot a b :=
  AdjoinRoot.mk (ellipticInfinityEquation a b)
    (ellipticInfinityFactor a b * (ellipticInfinityEquation a b).derivative)

theorem weierstrassInfinityLocalizingElement_sub_one_dvd (a b : R) :
    AdjoinRoot.root (ellipticInfinityEquation a b) ∣
      weierstrassInfinityLocalizingElement a b - 1 := by
  have h : Polynomial.X ∣
      ellipticInfinityFactor a b * (ellipticInfinityEquation a b).derivative - 1 := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    simp [ellipticInfinityEquation, ellipticInfinityFactor, Polynomial.derivative_sub,
      Polynomial.derivative_mul, Polynomial.C_pow]
    simp only [← Polynomial.C_pow, Polynomial.derivative_C, Polynomial.eval_zero]
  obtain ⟨q, hq⟩ := h
  refine ⟨AdjoinRoot.mk _ q, ?_⟩
  rw [← AdjoinRoot.mk_X]
  simpa only [weierstrassInfinityLocalizingElement, map_sub, map_one, map_mul] using
    congrArg (AdjoinRoot.mk (ellipticInfinityEquation a b)) hq

/-- Every point of the Y=1 chart at infinity belongs to the localization open. -/
theorem weierstrassInfinityLocalizingElement_not_mem (a b : R)
    (p : Ideal (WeierstrassInfinityAdjoinRoot a b)) (hp : p.IsPrime)
    (hz : AdjoinRoot.root (ellipticInfinityEquation a b) ∈ p) :
    weierstrassInfinityLocalizingElement a b ∉ p := by
  intro hg
  have hsub : weierstrassInfinityLocalizingElement a b - 1 ∈ p := by
    obtain ⟨q, hq⟩ := weierstrassInfinityLocalizingElement_sub_one_dvd a b
    exact hq ▸ p.mul_mem_right q hz
  have hone : (1 : WeierstrassInfinityAdjoinRoot a b) ∈ p := by
    simpa using p.sub_mem hg hsub
  exact hp.ne_top (p.eq_top_iff_one.mpr hone)

def weierstrassInfinityLocalizationMap (a b : R) :
    Sp (EllipticInfinityRing a b) ⟶ Sp (WeierstrassInfinityAdjoinRoot a b) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (WeierstrassInfinityAdjoinRoot a b)
      (Localization.Away (weierstrassInfinityLocalizingElement a b))))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
instance (a b : R) : IsOpenImmersion (weierstrassInfinityLocalizationMap a b) := by
  unfold weierstrassInfinityLocalizationMap
  exact Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of (WeierstrassInfinityAdjoinRoot a b))
    (weierstrassInfinityLocalizingElement a b)

/-- The localized étale affine scheme embeds as a principal open in Y=1. -/
def weierstrassInfinityLocalInclusion (a b : R) :
    Sp (EllipticInfinityRing a b) ⟶
      Sp (MvPolynomial (Fin 2) R ⧸ Ideal.span {weierstrassInfinityChartEquation a b}) :=
  Sp.map ((algebraMap (WeierstrassInfinityAdjoinRoot a b) (EllipticInfinityRing a b)).comp
    (weierstrassInfinityChartRingEquiv a b).toRingHom)

set_option backward.isDefEq.respectTransparency false in
theorem weierstrassInfinityLocalInclusion_factor (a b : R) :
    weierstrassInfinityLocalInclusion a b = weierstrassInfinityLocalizationMap a b ≫
      (Scheme.Spec.mapIso (weierstrassInfinityChartRingEquiv a b).toCommRingCatIso.op).hom := by
  unfold weierstrassInfinityLocalInclusion
  rw [Sp.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
instance (a b : R) : IsOpenImmersion (weierstrassInfinityLocalInclusion a b) := by
  rw [weierstrassInfinityLocalInclusion_factor]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem weierstrassInfinityChartRingEquiv_z (a b : R) :
    weierstrassInfinityChartRingEquiv a b
      (Ideal.Quotient.mk (Ideal.span {weierstrassInfinityChartEquation a b}) (MvPolynomial.X 1)) =
      AdjoinRoot.root (ellipticInfinityEquation a b) := by
  change AdjoinRoot.mk _ (weierstrassInfinityCoordinates R (MvPolynomial.X 1)) = _
  rw [weierstrassInfinityCoordinates_z, AdjoinRoot.mk_X]

set_option backward.isDefEq.respectTransparency false in
theorem weierstrassInfinityLocalInclusion_mem_of_not_mem_z (a b : R)
    (p : Sp (MvPolynomial (Fin 2) R ⧸ Ideal.span {weierstrassInfinityChartEquation a b}))
    (hp : p ∉ PrimeSpectrum.basicOpen
      (Ideal.Quotient.mk (Ideal.span {weierstrassInfinityChartEquation a b}) (MvPolynomial.X 1))) :
    p ∈ (weierstrassInfinityLocalInclusion a b).opensRange := by
  let e := (Scheme.Spec.mapIso (weierstrassInfinityChartRingEquiv a b).toCommRingCatIso.op).hom
  let u := weierstrassInfinityLocalizationMap a b
  obtain ⟨s, rfl⟩ := e.homeomorph.surjective p
  have hpre : e ⁻¹ᵁ PrimeSpectrum.basicOpen
      (Ideal.Quotient.mk (Ideal.span {weierstrassInfinityChartEquation a b}) (MvPolynomial.X 1)) =
        PrimeSpectrum.basicOpen (AdjoinRoot.root (ellipticInfinityEquation a b)) := by
    change Spec.map (weierstrassInfinityChartRingEquiv a b).toCommRingCatIso.hom ⁻¹ᵁ
      PrimeSpectrum.basicOpen _ = _
    rw [SpecMap_preimage_basicOpen]
    exact congrArg PrimeSpectrum.basicOpen (weierstrassInfinityChartRingEquiv_z a b)
  have hroot : AdjoinRoot.root (ellipticInfinityEquation a b) ∈
      (s : PrimeSpectrum (WeierstrassInfinityAdjoinRoot a b)).asIdeal := by
    have hs : s ∉ PrimeSpectrum.basicOpen (AdjoinRoot.root (ellipticInfinityEquation a b)) := by
      rw [← hpre]
      exact hp
    exact Classical.not_not.mp ((not_congr (PrimeSpectrum.mem_basicOpen
      (AdjoinRoot.root (ellipticInfinityEquation a b)) s)).mp hs)
  have hs : s ∈ u.opensRange := by
    have hrange : (weierstrassInfinityLocalizationMap a b).opensRange =
        PrimeSpectrum.basicOpen (weierstrassInfinityLocalizingElement a b) := by
      unfold weierstrassInfinityLocalizationMap
      exact Scheme.Hom.opensRange_localizationAway
        (R := CommRingCat.of (WeierstrassInfinityAdjoinRoot a b))
        (weierstrassInfinityLocalizingElement a b)
    change s ∈ (weierstrassInfinityLocalizationMap a b).opensRange
    rw [hrange]
    exact weierstrassInfinityLocalizingElement_not_mem a b _ s.isPrime hroot
  obtain ⟨t, ht⟩ := Scheme.Hom.mem_opensRange.mp hs
  apply Scheme.Hom.mem_opensRange.mpr
  refine ⟨t, ?_⟩
  rw [weierstrassInfinityLocalInclusion_factor]
  exact congrArg e ht

end Bertrand325


-- BEGIN BertrandWeierstrassProjectiveSmooth.lean
namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open MvPolynomial
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

theorem weierstrassAffineChartInclusion_over (a b : R) :
    weierstrassAffineChartInclusion a b ≫ weierstrassProjectiveStructure a b =
      Sp.map (algebraMap R (EllipticAffineRing a b)) :=
  weierstrassChartInclusion_over _ _ _ _

theorem weierstrassInfinityChartInclusion_over (a b : R) :
    weierstrassInfinityChartInclusion a b ≫ weierstrassProjectiveStructure a b =
      Sp.map (algebraMap R (WeierstrassInfinityPlaneRing a b)) :=
  weierstrassChartInclusion_over _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem weierstrassInfinityChartInclusion_preimage_affine (a b : R) :
    (weierstrassInfinityChartInclusion a b) ⁻¹ᵁ
        (weierstrassAffineChartInclusion a b).opensRange =
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk
        (Ideal.span {weierstrassInfinityChartEquation a b}) (X 1)) := by
  let j := weierstrassInfinityChartInclusion a b
  let ι := (weierstrassProjectiveIdeal a b).subschemeι
  let Y := PSpace.relChart (Sp R) (1 : Fin 3)
  let Z := PSpace.relChart (Sp R) (2 : Fin 3)
  have hY : (j ≫ ι) ⁻¹ᵁ Y = ⊤ := by
    rw [Scheme.Hom.comp_preimage]
    change j ⁻¹ᵁ ι ⁻¹ᵁ Y = ⊤
    rw [← weierstrassInfinityChartInclusion_range, Scheme.Hom.preimage_opensRange]
  calc
    _ = (j ≫ ι) ⁻¹ᵁ Z := by rw [weierstrassAffineChartInclusion_range, Scheme.Hom.comp_preimage]
    _ = (j ≫ ι) ⁻¹ᵁ (Y ⊓ Z) := by rw [Scheme.Hom.preimage_inf, hY, top_inf_eq]
    _ = _ := by
      rw [← PSpace.basicOpen_relRatio]
      have h₁ : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
      rw [← h₁, ← weierstrassChartCoordinates_X]
      exact weierstrassChartInclusion_preimage_basicOpen _ _ _ _ _

/-- The étale affine neighborhood of the actual infinity section. -/
def weierstrassInfinityProjectiveInclusion (a b : R) :
    Sp (EllipticInfinityRing a b) ⟶ weierstrassProjectiveScheme a b :=
  weierstrassInfinityLocalInclusion a b ≫ weierstrassInfinityChartInclusion a b

instance (a b : R) : IsOpenImmersion (weierstrassInfinityProjectiveInclusion a b) := by
  unfold weierstrassInfinityProjectiveInclusion
  infer_instance

theorem weierstrassInfinityProjectiveInclusion_over (a b : R) :
    weierstrassInfinityProjectiveInclusion a b ≫ weierstrassProjectiveStructure a b =
      Sp.map (algebraMap R (EllipticInfinityRing a b)) := by
  unfold weierstrassInfinityProjectiveInclusion weierstrassInfinityLocalInclusion
  rw [Category.assoc, weierstrassInfinityChartInclusion_over, ← Sp.map_comp]
  unfold Sp.map
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change algebraMap (WeierstrassInfinityAdjoinRoot a b) (EllipticInfinityRing a b)
    (weierstrassInfinityChartRingEquiv a b
      (Ideal.Quotient.mk (Ideal.span {weierstrassInfinityChartEquation a b}) (C r))) =
    algebraMap R (EllipticInfinityRing a b) r
  change algebraMap (WeierstrassInfinityAdjoinRoot a b) (EllipticInfinityRing a b)
    (AdjoinRoot.mk _ (weierstrassInfinityCoordinates R (C r))) = _
  rw [weierstrassInfinityCoordinates_C]
  exact (IsScalarTower.algebraMap_apply R (WeierstrassInfinityAdjoinRoot a b)
    (EllipticInfinityRing a b) r).symm

theorem weierstrassProjective_exists_affine_or_infinity (a b : R)
    (p : weierstrassProjectiveScheme a b) :
    p ∈ (weierstrassAffineChartInclusion a b).opensRange ∨
      p ∈ (weierstrassInfinityProjectiveInclusion a b).opensRange := by
  by_cases hz : p ∈ (weierstrassAffineChartInclusion a b).opensRange
  · exact Or.inl hz
  right
  have hc := weierstrassChart_pair_cover a b _ (weierstrassProjectiveIdeal_stalk a b)
  rw [← weierstrassAffineChartInclusion_range, ← weierstrassInfinityChartInclusion_range] at hc
  have hp : p ∈ (weierstrassInfinityChartInclusion a b).opensRange := by
    apply Or.resolve_left _ hz
    rw [← TopologicalSpace.Opens.mem_sup, hc]
    exact TopologicalSpace.Opens.mem_top _
  obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp hp
  have hq : q ∉ PrimeSpectrum.basicOpen (Ideal.Quotient.mk
      (Ideal.span {weierstrassInfinityChartEquation a b}) (X 1)) := by
    rw [← weierstrassInfinityChartInclusion_preimage_affine]
    exact hz
  obtain ⟨t, ht⟩ := Scheme.Hom.mem_opensRange.mp
    (weierstrassInfinityLocalInclusion_mem_of_not_mem_z a b q hq)
  exact Scheme.Hom.mem_opensRange.mpr
    ⟨t, congrArg (weierstrassInfinityChartInclusion a b) ht⟩

def weierstrassAffineInfinityCoverObj (a b : R) : Bool → Scheme
  | false => Sp (EllipticAffineRing a b)
  | true => Sp (EllipticInfinityRing a b)

def weierstrassAffineInfinityCoverMap (a b : R) :
    (n : Bool) → weierstrassAffineInfinityCoverObj a b n ⟶ weierstrassProjectiveScheme a b
  | false => weierstrassAffineChartInclusion a b
  | true => weierstrassInfinityProjectiveInclusion a b

def weierstrassAffineInfinityCover (a b : R) : (weierstrassProjectiveScheme a b).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (weierstrassAffineInfinityCoverObj a b)
    (weierstrassAffineInfinityCoverMap a b) (fun p => by
      rcases weierstrassProjective_exists_affine_or_infinity a b p with hp | hp
      · obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
        exact ⟨false, q, hq⟩
      · obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
        exact ⟨true, q, hq⟩)
    (fun n => by
      cases n
      · exact inferInstanceAs (IsOpenImmersion (weierstrassAffineChartInclusion a b))
      · exact inferInstanceAs (IsOpenImmersion (weierstrassInfinityProjectiveInclusion a b)))

theorem weierstrassProjectiveStructure_smooth (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    Smooth (weierstrassProjectiveStructure a b) := by
  let cover := weierstrassAffineInfinityCover a b
  letI (n : cover.I₀) : IsAffine (cover.X n) := by
    change Bool at n
    change IsAffine (weierstrassAffineInfinityCoverObj a b n)
    cases n
    · exact inferInstanceAs (IsAffine (Sp (EllipticAffineRing a b)))
    · exact inferInstanceAs (IsAffine (Sp (EllipticInfinityRing a b)))
  apply (HasRingHomProperty.iff_of_source_openCover (P := @Smooth)
    (f := weierstrassProjectiveStructure a b) cover).mpr
  intro n
  rw [← HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
  change Smooth (weierstrassAffineInfinityCoverMap a b n ≫ weierstrassProjectiveStructure a b)
  cases n
  · change Smooth (weierstrassAffineChartInclusion a b ≫ weierstrassProjectiveStructure a b)
    rw [weierstrassAffineChartInclusion_over, Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (ellipticAffine_smooth h2 hD)
  · change Smooth (weierstrassInfinityProjectiveInclusion a b ≫ weierstrassProjectiveStructure a b)
    rw [weierstrassInfinityProjectiveInclusion_over, Sp.map,
      HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (ellipticInfinity_smooth a b)

end Bertrand325


-- BEGIN BertrandWeierstrassBoundary.lean
namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open MvPolynomial
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

/-- The projective coordinate ideal of the hyperplane xᵢ=0. -/
def weierstrassPlaneCoordinateIdeal (R : Type) [CommRing R] (i : Fin 3) :
    (weierstrassProjectivePlane R).IdealSheafData :=
  (Scheme.IdealSheafData.exists_ideal_line
    (PSpace.reg_poly (isHomogeneous_X R i))).choose

theorem weierstrassPlaneCoordinateIdeal_stalk (i : Fin 3)
    (t : weierstrassProjectivePlane R) :
    (weierstrassPlaneCoordinateIdeal R i).stalk t = Ideal.span {PSpace.relX (Sp R) i t} := by
  rw [weierstrassPlaneCoordinateIdeal]
  simpa only [PSpace.poly_X] using (Scheme.IdealSheafData.exists_ideal_line
    (PSpace.reg_poly (isHomogeneous_X R i))).choose_spec t

/-- The scheme-theoretic infinity section [0:1:0] inside the cubic is
cut out by the two coordinates X and Z. -/
def weierstrassBoundary (a b : R) : (weierstrassProjectiveScheme a b).IdealSheafData :=
  (weierstrassPlaneCoordinateIdeal R 0 ⊔ weierstrassPlaneCoordinateIdeal R 2).comap
    (weierstrassProjectiveIdeal a b).subschemeι

theorem weierstrassBoundary_stalk (a b : R) (p : weierstrassProjectiveScheme a b) :
    (weierstrassBoundary a b).stalk p =
      Ideal.span
        {(weierstrassProjectiveIdeal a b).subschemeι.mapOs p
          (PSpace.relX (Sp R) (0 : Fin 3) ((weierstrassProjectiveIdeal a b).subschemeι p)),
         (weierstrassProjectiveIdeal a b).subschemeι.mapOs p
          (PSpace.relX (Sp R) (2 : Fin 3) ((weierstrassProjectiveIdeal a b).subschemeι p))} := by
  rw [weierstrassBoundary, Scheme.IdealSheafData.stalk_comap, Scheme.IdealSheafData.stalk_sup,
    weierstrassPlaneCoordinateIdeal_stalk, weierstrassPlaneCoordinateIdeal_stalk,
    Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    ← Ideal.span_union, Set.singleton_union]

/-- The support of the infinity section is exactly the complement of
the short Weierstrass affine chart. -/
theorem weierstrassBoundary_mem_support (a b : R) (p : weierstrassProjectiveScheme a b) :
    p ∈ (weierstrassBoundary a b).support ↔ p ∉ (weierstrassAffineChartInclusion a b).opensRange := by
  let I := weierstrassProjectiveIdeal a b
  let t := I.subschemeι p
  let x := PSpace.relX (Sp R) (0 : Fin 3) t
  let y := PSpace.relX (Sp R) (1 : Fin 3) t
  let z := PSpace.relX (Sp R) (2 : Fin 3) t
  let A := (prod.fst : weierstrassProjectivePlane R ⟶ Sp R).spCoord a t
  let B := (prod.fst : weierstrassProjectivePlane R ⟶ Sp R).spCoord b t
  let f := I.subschemeι.mapOs p
  rw [(weierstrassBoundary a b).mem_support_iff_stalk_le, weierstrassBoundary_stalk,
    weierstrassAffineChartInclusion_range, Ideal.span_le]
  have hlocal (r : (weierstrassProjectivePlane R).Os t) :
      f r ∈ IsLocalRing.maximalIdeal _ ↔ r ∈ IsLocalRing.maximalIdeal _ := by
    rw [← not_iff_not, IsLocalRing.notMem_maximalIdeal, IsLocalRing.notMem_maximalIdeal]
    exact isUnit_map_iff f r
  have hzcriterion : z ∈ IsLocalRing.maximalIdeal _ ↔
      t ∉ PSpace.relChart (Sp R) (2 : Fin 3) := by
    rw [← not_iff_not, IsLocalRing.notMem_maximalIdeal, Classical.not_not]
    exact PSpace.isUnit_relX (Sp R) (2 : Fin 3) t
  change {f x, f z} ⊆ (↑(IsLocalRing.maximalIdeal (I.subscheme.Os p)) : Set _) ↔
    t ∉ PSpace.relChart (Sp R) (2 : Fin 3)
  rw [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, SetLike.mem_coe,
    hlocal, hlocal, ← hzcriterion]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  let M := IsLocalRing.maximalIdeal ((weierstrassProjectivePlane R).Os t)
  have hsupport : t ∈ I.support := by
    change I.subschemeι p ∈ I.support
    exact I.range_subschemeι.le ⟨p, rfl⟩
  have hpol : PSpace.poly (weierstrassHomogeneousEquation a b) t ∈ M := by
    apply I.mem_support_iff_stalk_le.mp hsupport
    rw [weierstrassProjectiveIdeal_stalk]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hformula : PSpace.poly (weierstrassHomogeneousEquation a b) t =
      y ^ 2 * z - x ^ 3 - A * x * z ^ 2 - B * z ^ 3 := by
    simp only [weierstrassHomogeneousEquation, map_sub, map_mul, map_pow,
      PSpace.poly_X, PSpace.poly_C, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      x, y, z, A, B]
  have hx3 : x ^ 3 ∈ M := by
    have h : x ^ 3 = y ^ 2 * z - A * x * z ^ 2 - B * z ^ 3 -
        PSpace.poly (weierstrassHomogeneousEquation a b) t := by
      rw [hformula]
      ring
    rw [h]
    refine M.sub_mem (M.sub_mem (M.sub_mem (M.mul_mem_left _ hz) ?_) ?_) hpol
    · exact M.mul_mem_left _ (M.pow_mem_of_mem hz 2 (by decide))
    · exact M.mul_mem_left _ (M.pow_mem_of_mem hz 3 (by decide))
  exact (show M.IsPrime from inferInstance).mem_of_pow_mem 3 hx3

end Bertrand325


-- BEGIN BertrandWeierstrassBoundaryChart.lean
namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry Polynomial

variable {R : Type} [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- Each projective coordinate ideal becomes the corresponding ratio
ideal in the canonical affine chart. -/
theorem weierstrassPlaneCoordinateIdeal_comap_chart (i j : Fin 3) :
    (weierstrassPlaneCoordinateIdeal R j).comap (weierstrassPlaneChart R i).2.fromSpec =
      Sp.ideal (Ideal.span {PSpace.relRatio (Sp R) i j}) := by
  let U := weierstrassPlaneChart R i
  let f := U.2.fromSpec
  refine Scheme.IdealSheafData.ext_stalk fun t => ?_
  have ht : f t ∈ U.1 := U.2.range_fromSpec.le ⟨t, rfl⟩
  have hratio : f.mapOs t ((weierstrassProjectivePlane R).germOs U.1 (f t) ht
      (PSpace.relRatio (Sp R) i j)) = Sp.raw (PSpace.relRatio (Sp R) i j) t := by
    rw [Scheme.Hom.mapOs_germOs, Sp.raw_eq_germ, U.2.fromSpec_app_self,
      ConcreteCategory.comp_apply, Scheme.germOs_res]
    rfl
  have hcoord :
      PSpace.relX (Sp R) j (f t) =
        PSpace.relX (Sp R) i (f t) *
          (weierstrassProjectivePlane R).germOs U.1 (f t) ht (PSpace.relRatio (Sp R) i j) := by
    simpa only [PSpace.poly_X, PSpace.chartPoly_X, pow_one] using
      PSpace.poly_eq i (MvPolynomial.isHomogeneous_X R j) (f t) ht
  rw [Scheme.IdealSheafData.stalk_comap, weierstrassPlaneCoordinateIdeal_stalk,
    Sp.stalk_ideal, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  change Ideal.span {f.mapOs t (PSpace.relX (Sp R) j (f t))} = _
  rw [hcoord, map_mul, hratio, Sp.raw_apply]
  exact Ideal.span_singleton_mul_left_unit
    (((PSpace.isUnit_relX (Sp R) i (f t)).mpr ht).map (f.mapOs t)) _

set_option backward.isDefEq.respectTransparency false in
theorem weierstrassBoundary_comap_infinityChart (a b : R) :
    (weierstrassBoundary a b).comap (weierstrassInfinityChartInclusion a b) =
      Sp.ideal (Ideal.span
        {Ideal.Quotient.mk (Ideal.span {weierstrassInfinityChartEquation a b}) (MvPolynomial.X 0),
         Ideal.Quotient.mk (Ideal.span {weierstrassInfinityChartEquation a b}) (MvPolynomial.X 1)}) := by
  let I := weierstrassProjectiveIdeal a b
  let U := weierstrassPlaneChart R (1 : Fin 3)
  let q := weierstrassInfinityChartEquation a b
  let e := weierstrassChartCoordinates R (1 : Fin 3)
  let e' := Ideal.quotientEquiv (Ideal.span {q}) (I.ideal U) e (by
    change I.ideal U = (Ideal.span {q}).map e.toRingHom
    rw [weierstrassProjectiveIdeal_infinityChart, Ideal.map_span, Set.image_singleton]
    rfl)
  let k : Γ(weierstrassProjectivePlane R, U) →+* WeierstrassInfinityPlaneRing a b :=
    e'.symm.toRingHom.comp (Ideal.Quotient.mk (I.ideal U))
  have hm : weierstrassInfinityChartInclusion a b ≫ I.subschemeι = Sp.map k ≫ U.2.fromSpec := by
    unfold weierstrassInfinityChartInclusion
    rw [weierstrassChartInclusion_comp_ambient]
    change Sp.map e'.symm.toRingHom ≫ Sp.map (Ideal.Quotient.mk (I.ideal U)) ≫ U.2.fromSpec = _
    rw [← Category.assoc, ← Sp.map_comp]
  have hx : k (PSpace.relRatio (Sp R) (1 : Fin 3) 0) =
      Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 0) := by
    have h₀ : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
    rw [← h₀, ← weierstrassChartCoordinates_X]
    change e'.symm (Ideal.Quotient.mk (I.ideal U) (e (MvPolynomial.X 0))) = _
    rw [Ideal.quotientEquiv_symm_mk, e.symm_apply_apply]
  have hz : k (PSpace.relRatio (Sp R) (1 : Fin 3) 2) =
      Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 1) := by
    have h₁ : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
    rw [← h₁, ← weierstrassChartCoordinates_X]
    change e'.symm (Ideal.Quotient.mk (I.ideal U) (e (MvPolynomial.X 1))) = _
    rw [Ideal.quotientEquiv_symm_mk, e.symm_apply_apply]
  unfold weierstrassBoundary
  rw [← Scheme.IdealSheafData.comap_comp, hm, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_sup, weierstrassPlaneCoordinateIdeal_comap_chart,
    weierstrassPlaneCoordinateIdeal_comap_chart, Scheme.IdealSheafData.comap_sup,
    Sp.comap_ideal, Sp.comap_ideal, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton, hx, hz]
  refine (Sp.ideal.toOrderIso.map_sup _ _).symm.trans ?_
  rw [← Ideal.span_union, Set.singleton_union]
  rfl

theorem ellipticInfinityIdeal_eq_span (a b : R) :
    Ideal.span {ellipticInfinityX a b, ellipticInfinityZ a b} =
      Ideal.span {ellipticInfinityX a b} := by
  let S := EllipticInfinityRing a b
  let x := ellipticInfinityX a b
  let z := ellipticInfinityZ a b
  let g := Polynomial.aeval z (ellipticInfinityFactor a b)
  have hu : IsUnit g := by
    have h : IsUnit (Polynomial.aeval z (ellipticInfinityFactor a b *
        (ellipticInfinityEquation a b).derivative)) := polynomialJacobianRoot_unit _ _
    have he : Polynomial.aeval z (ellipticInfinityFactor a b *
        (ellipticInfinityEquation a b).derivative) =
          g * Polynomial.aeval z (ellipticInfinityEquation a b).derivative :=
      map_mul (Polynomial.aeval z) _ _
    exact ((Commute.all _ _).isUnit_mul_iff.mp ((congrArg (IsUnit : S → Prop) he).mp h)).1
  have hrel : z * g = x ^ 3 := by
    have h : Polynomial.aeval z (Polynomial.X * ellipticInfinityFactor a b -
        Polynomial.C (Polynomial.X ^ 3)) = 0 :=
      polynomialJacobianRoot_relation (ellipticInfinityEquation a b) (ellipticInfinityFactor a b)
    have he : Polynomial.aeval z (Polynomial.X * ellipticInfinityFactor a b -
        Polynomial.C (Polynomial.X ^ 3)) = z * g - x ^ 3 := by
      simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_pow,
        g, x, ellipticInfinityX]
    exact sub_eq_zero.mp (he.symm.trans h)
  apply Ideal.span_pair_eq_span_left_iff_dvd.mpr
  refine ⟨x ^ 2 * ↑hu.unit⁻¹, ?_⟩
  have hinv : g * ↑hu.unit⁻¹ = (1 : S) :=
    (congrArg (fun y : S => y * (↑hu.unit⁻¹ : S)) hu.unit_spec).symm.trans hu.unit.mul_inv
  calc
    z = z * (g * ↑hu.unit⁻¹) := by rw [hinv, mul_one]
    _ = (z * g) * ↑hu.unit⁻¹ := by rw [mul_assoc]
    _ = x * (x ^ 2 * ↑hu.unit⁻¹) := by rw [hrel]; ring

set_option backward.isDefEq.respectTransparency false in
theorem weierstrassBoundary_comap_infinityLocal (a b : R) :
    (weierstrassBoundary a b).comap (weierstrassInfinityProjectiveInclusion a b) =
      Sp.ideal (Ideal.span {ellipticInfinityX a b}) := by
  let h := algebraMap (WeierstrassInfinityAdjoinRoot a b) (EllipticInfinityRing a b)
  let e := weierstrassInfinityChartRingEquiv a b
  have hi : weierstrassInfinityLocalInclusion a b = Sp.map (h.comp e.toRingHom) := rfl
  have hx : e (Ideal.Quotient.mk (Ideal.span {weierstrassInfinityChartEquation a b})
      (MvPolynomial.X 0)) =
      algebraMap (R[X]) (WeierstrassInfinityAdjoinRoot a b) Polynomial.X := by
    change AdjoinRoot.mk _ (weierstrassInfinityCoordinates R (MvPolynomial.X 0)) = _
    rw [weierstrassInfinityCoordinates_x]
    rfl
  have hz : e (Ideal.Quotient.mk (Ideal.span {weierstrassInfinityChartEquation a b})
      (MvPolynomial.X 1)) = AdjoinRoot.root (ellipticInfinityEquation a b) :=
    weierstrassInfinityChartRingEquiv_z a b
  unfold weierstrassInfinityProjectiveInclusion
  rw [Scheme.IdealSheafData.comap_comp, weierstrassBoundary_comap_infinityChart, hi,
    Sp.comap_ideal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  change Sp.ideal (Ideal.span {h (e (Ideal.Quotient.mk _ (MvPolynomial.X 0))),
    h (e (Ideal.Quotient.mk _ (MvPolynomial.X 1)))}) = _
  rw [hx, hz]
  have hx' : h (algebraMap (R[X]) (WeierstrassInfinityAdjoinRoot a b) Polynomial.X) =
      ellipticInfinityX a b :=
    (IsScalarTower.algebraMap_apply (R[X]) (WeierstrassInfinityAdjoinRoot a b)
      (EllipticInfinityRing a b) Polynomial.X).symm
  rw [hx']
  exact congrArg Sp.ideal (ellipticInfinityIdeal_eq_span a b)

end Bertrand325


-- BEGIN BertrandWeierstrassSNC.lean
namespace Bertrand325

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry Polynomial

variable {R : Type} [CommRing R]

/-- The actual infinity section is a relative simple normal crossings
boundary on the smooth projective Weierstrass model. -/
theorem weierstrassProjectiveStructure_snc (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    (weierstrassProjectiveStructure a b).SNC (fun _ : Unit => weierstrassBoundary a b) := by
  let S := EllipticInfinityRing a b
  let π := weierstrassProjectiveStructure a b
  let j := weierstrassInfinityProjectiveInclusion a b
  let m := Sp.map (algebraMap (R[X]) S)
  let K := Sp.ideal (Ideal.span {Polynomial.X (R := R)})
  haveI hSmooth : Smooth π := weierstrassProjectiveStructure_smooth a b h2 hD
  haveI hEtale : Algebra.Etale (R[X]) S := ellipticInfinity_etale a b
  haveI hSmoothLocal : Smooth m := by
    change Smooth (Sp.map (algebraMap (R[X]) S))
    rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have he : m ≫ Sp.map Polynomial.C = j ≫ π := by
    change Sp.map (algebraMap (R[X]) S) ≫ Sp.map Polynomial.C = j ≫ π
    rw [← Sp.map_comp, weierstrassInfinityProjectiveInclusion_over]
    congr 1
  have hK : K.comap m = (weierstrassBoundary a b).comap j := by
    change (Sp.ideal (Ideal.span {Polynomial.X (R := R)})).comap
      (Sp.map (algebraMap (R[X]) S)) = _
    rw [Sp.comap_ideal, Ideal.map_span, Set.image_singleton,
      weierstrassBoundary_comap_infinityLocal]
    rfl
  have hSNC : (j ≫ π).SNC (fun _ : Unit => (weierstrassBoundary a b).comap j) := by
    rw [← he, ← hK]
    exact (Sp.snc_polynomial Polynomial.X Polynomial.separable_X).precomp m
  refine Scheme.Hom.snc_iff.mpr fun p => ?_
  rcases weierstrassProjective_exists_affine_or_infinity a b p with ha | hi
  · refine Scheme.Hom.SNCAt.of_inactive (fun _ hp => ?_) (π.smoothAt p)
    exact (weierstrassBoundary_mem_support a b p).mp hp ha
  · obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp hi
    exact (hSNC.sncAt q).of_open

end Bertrand325
