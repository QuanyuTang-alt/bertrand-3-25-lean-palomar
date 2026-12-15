module

public import Bertrand325.EllipticSmooth
public import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence
open MvPolynomial
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

/-- The homogeneous short Weierstrass cubic over the coefficient ring. -/
def weierstrassHomogeneousEquation (a b : R) : MvPolynomial (Fin 3) R :=
  X 1 ^ 2 * X 2 - X 0 ^ 3 - C a * X 0 * X 2 ^ 2 - C b * X 2 ^ 3

theorem weierstrassHomogeneousEquation_degree (a b : R) :
    (weierstrassHomogeneousEquation a b).IsHomogeneous 3 := by
  have h₀ : (X (R := R) (1 : Fin 3) ^ 2 * X 2).IsHomogeneous 3 :=
    (isHomogeneous_X_pow _ _).mul (isHomogeneous_X _ _)
  have h₁ : (X (R := R) (0 : Fin 3) ^ 3).IsHomogeneous 3 := isHomogeneous_X_pow _ _
  have h₂ : (C a * X (0 : Fin 3) * X 2 ^ 2).IsHomogeneous 3 :=
    ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X_pow _ _)
  have h₃ : (C b * X (2 : Fin 3) ^ 3).IsHomogeneous 3 :=
    (isHomogeneous_C _ _).mul (isHomogeneous_X_pow _ _)
  exact ((h₀.sub h₁).sub h₂).sub h₃

/-- The relative projective plane over the chosen coefficient ring. -/
abbrev weierstrassProjectivePlane (R : Type) [CommRing R] : Scheme :=
  Sp R ⨯ PSpace (Fin 3)

/-- The usual affine open on which the indicated homogeneous coordinate is
invertible. -/
abbrev weierstrassPlaneChart (R : Type) [CommRing R] (i : Fin 3) :
    (weierstrassProjectivePlane R).affineOpens :=
  ⟨PSpace.relChart (Sp R) i, PSpace.isAffineOpen_relChart (Sp R) i⟩

/-- Coordinates for a relative chart, indexed in increasing order of the
two remaining homogeneous coordinates. -/
def weierstrassChartCoordinates (R : Type) [CommRing R] (i : Fin 3) :
    MvPolynomial (Fin 2) R ≃+* Γ(weierstrassProjectivePlane R, weierstrassPlaneChart R i) :=
  (MvPolynomial.renameEquiv R (finSuccAboveEquiv i)).toRingEquiv.trans
    (PSpace.relChartSpecEquiv (CommRingCat.of R) i)

@[simp] theorem weierstrassChartCoordinates_X (i : Fin 3) (j : Fin 2) :
    weierstrassChartCoordinates R i (X j) = PSpace.relRatio (Sp R) i (i.succAbove j) := by
  change PSpace.relChartSpecEquiv (CommRingCat.of R) i
    (MvPolynomial.renameEquiv R (finSuccAboveEquiv i) (X j)) = _
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, PSpace.relChartSpecEquiv_X]
  rfl

theorem weierstrassChartCoordinates_C (i : Fin 3) (c : R) :
    weierstrassChartCoordinates R i (C c) =
      PSpace.chartPoly i (C c : MvPolynomial (Fin 3) R) := by
  change PSpace.relChartSpecEquiv (CommRingCat.of R) i
    (MvPolynomial.renameEquiv R (finSuccAboveEquiv i) (C c)) = _
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
    ← PSpace.chartPoly_rename, MvPolynomial.rename_C]

/-- Introduce the chart's omitted coordinate in the homogeneous
polynomial ring. -/
theorem weierstrassChartCoordinates_eq_chartPoly_rename (i : Fin 3)
    (p : MvPolynomial (Fin 2) R) :
    weierstrassChartCoordinates R i p = PSpace.chartPoly i (rename i.succAbove p) := by
  change PSpace.relChartSpecEquiv (CommRingCat.of R) i
    (MvPolynomial.renameEquiv R (finSuccAboveEquiv i) p) = _
  rw [← PSpace.chartPoly_rename, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_rename]
  rfl

/-- The dehomogenized equation on Z=1 is the affine Weierstrass equation. -/
theorem weierstrassChartCoordinates_affineEquation (a b : R) :
    weierstrassChartCoordinates R (2 : Fin 3) (ellipticAffineEquation a b) =
      PSpace.chartPoly (2 : Fin 3) (weierstrassHomogeneousEquation a b) := by
  rw [weierstrassChartCoordinates_eq_chartPoly_rename]
  have h₀ : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have h₁ : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  have hpoly : rename (2 : Fin 3).succAbove (ellipticAffineEquation a b) =
      X 1 ^ 2 - X 0 ^ 3 - C a * X 0 - C b := by
    simp only [ellipticAffineEquation, map_sub, map_add, map_pow, map_mul,
      rename_X, rename_C, h₀, h₁]
    ring
  rw [hpoly]
  simp only [weierstrassHomogeneousEquation, map_sub, map_pow, map_mul, PSpace.chartPoly_X,
    PSpace.relRatio_self, one_pow, mul_one]

/-- The equation on Y=1, ordered as x=X/Y and z=Z/Y. -/
def weierstrassInfinityChartEquation (a b : R) : MvPolynomial (Fin 2) R :=
  X 1 - X 0 ^ 3 - C a * X 0 * X 1 ^ 2 - C b * X 1 ^ 3

theorem weierstrassChartCoordinates_infinityEquation (a b : R) :
    weierstrassChartCoordinates R (1 : Fin 3) (weierstrassInfinityChartEquation a b) =
      PSpace.chartPoly (1 : Fin 3) (weierstrassHomogeneousEquation a b) := by
  rw [weierstrassChartCoordinates_eq_chartPoly_rename]
  have h₀ : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have h₁ : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have hpoly : rename (1 : Fin 3).succAbove (weierstrassInfinityChartEquation a b) =
      X 2 - X 0 ^ 3 - C a * X 0 * X 2 ^ 2 - C b * X 2 ^ 3 := by
    simp only [weierstrassInfinityChartEquation, map_sub, map_pow, map_mul,
      rename_X, rename_C, h₀, h₁]
  rw [hpoly]
  simp only [weierstrassHomogeneousEquation, map_sub, map_pow, map_mul, PSpace.chartPoly_X,
    PSpace.relRatio_self, one_pow, one_mul]

/-- The chart ideal of the homogeneous cubic is generated by its
dehomogenization. The homogeneous-to-affine factor is a unit at every
point of the chart. -/
theorem weierstrassChart_ideal (a b : R) (i : Fin 3)
    (I : (weierstrassProjectivePlane R).IdealSheafData)
    (hI : ∀ x, I.stalk x = Ideal.span {PSpace.poly (weierstrassHomogeneousEquation a b) x}) :
    I.ideal (weierstrassPlaneChart R i) =
      Ideal.span {PSpace.chartPoly i (weierstrassHomogeneousEquation a b)} := by
  let U := weierstrassPlaneChart R i
  refine Scheme.IdealSheafData.ideal_ext U.2 fun x hx => ?_
  rw [I.map_germOs_ideal U x hx, hI]
  change Ideal.span {PSpace.poly (weierstrassHomogeneousEquation a b) x} =
    (Ideal.span {PSpace.chartPoly i (weierstrassHomogeneousEquation a b)}).map
      ((Sp R ⨯ PSpace (Fin 3)).germOs (PSpace.relChart (Sp R) i) x hx)
  rw [Ideal.map_span, Set.image_singleton,
    PSpace.poly_eq i (weierstrassHomogeneousEquation_degree a b) x hx]
  exact Ideal.span_singleton_mul_left_unit
    (((PSpace.isUnit_relX (Sp R) i x).mpr hx).pow 3) _

/-- The affine spectrum of a dehomogenized chart equation is isomorphic to
the affine scheme used in the closed subscheme's cover. -/
def weierstrassChartSpectrumIso (I : (weierstrassProjectivePlane R).IdealSheafData)
    (i : Fin 3) (q : MvPolynomial (Fin 2) R)
    (h : I.ideal (weierstrassPlaneChart R i) =
      Ideal.span {weierstrassChartCoordinates R i q}) :
    Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span {q})) ≅
      Spec (I.subschemeCover.X (weierstrassPlaneChart R i)) := by
  let e := weierstrassChartCoordinates R i
  let e' := Ideal.quotientEquiv (Ideal.span {q}) (I.ideal (weierstrassPlaneChart R i)) e (by
    rw [h, Ideal.map_span, Set.image_singleton]
    rfl)
  exact (Scheme.Spec.mapIso e'.toCommRingCatIso.op).symm

/-- The actual open immersion of the affine equation into the closed
subscheme, obtained from its canonical affine-open cover. -/
def weierstrassChartInclusion (I : (weierstrassProjectivePlane R).IdealSheafData)
    (i : Fin 3) (q : MvPolynomial (Fin 2) R)
    (h : I.ideal (weierstrassPlaneChart R i) =
      Ideal.span {weierstrassChartCoordinates R i q}) :
    Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span {q})) ⟶ I.subscheme :=
  (weierstrassChartSpectrumIso I i q h).hom ≫ I.subschemeCover.f (weierstrassPlaneChart R i)

set_option backward.isDefEq.respectTransparency false in
instance (I : (weierstrassProjectivePlane R).IdealSheafData) (i : Fin 3)
    (q : MvPolynomial (Fin 2) R)
    (h : I.ideal (weierstrassPlaneChart R i) =
      Ideal.span {weierstrassChartCoordinates R i q}) :
    IsOpenImmersion (weierstrassChartInclusion I i q h) := by
  unfold weierstrassChartInclusion
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem weierstrassChartInclusion_range (I : (weierstrassProjectivePlane R).IdealSheafData)
    (i : Fin 3) (q : MvPolynomial (Fin 2) R)
    (h : I.ideal (weierstrassPlaneChart R i) =
      Ideal.span {weierstrassChartCoordinates R i q}) :
    (weierstrassChartInclusion I i q h).opensRange =
      I.subschemeι ⁻¹ᵁ (weierstrassPlaneChart R i).1 := by
  unfold weierstrassChartInclusion
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
    (I.opensRange_subschemeCover_map (weierstrassPlaneChart R i))

end Bertrand325
