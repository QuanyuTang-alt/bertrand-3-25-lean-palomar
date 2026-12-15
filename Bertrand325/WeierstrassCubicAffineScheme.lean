module

public import Bertrand325.WeierstrassCubicModel
public import Bertrand325.WeierstrassCubicAffineScale
public import Bertrand325.WeierstrassSnPair
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry
open MvPolynomial

variable {R : Type} [CommRing R]

private def cubicHomogeneousEquation (a b : R) : MvPolynomial (Fin 3) R :=
  X 1 ^ 2 * X 2 - C 4 * X 0 ^ 3 + C (-4 * a) * X 0 * X 2 ^ 2 + C (-4 * b) * X 2 ^ 3

private theorem cubicHomogeneousEquation_degree (a b : R) :
    (cubicHomogeneousEquation a b).IsHomogeneous 3 := by
  have h₁ : (X (R := R) (1 : Fin 3) ^ 2 * X 2).IsHomogeneous 3 :=
    (isHomogeneous_X_pow _ _).mul (isHomogeneous_X _ _)
  have h₂ : (C (R := R) (σ := Fin 3) 4 * X (0 : Fin 3) ^ 3).IsHomogeneous 3 :=
    (isHomogeneous_C _ _).mul (isHomogeneous_X_pow _ _)
  have h₃ : (C (-4 * a) * X (0 : Fin 3) * X 2 ^ 2).IsHomogeneous 3 :=
    ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X_pow _ _)
  have h₄ : (C (-4 * b) * X (2 : Fin 3) ^ 3).IsHomogeneous 3 :=
    (isHomogeneous_C _ _).mul (isHomogeneous_X_pow _ _)
  exact ((h₁.sub h₂).add h₃).add h₄

private theorem cubicHomogeneousEquation_section (a b : R) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    PSpace.poly (cubicHomogeneousEquation a b) =
      (weierstrassCubicModel a b h6 hD).section3 := by
  let π : weierstrassProjectivePlane R ⟶ Sp R := prod.fst
  change PSpace.poly (cubicHomogeneousEquation a b) =
    Cubic.eqn (π.rawMap (Sp.raw (-4 * a))) (π.rawMap (Sp.raw (-4 * b))) (PSpace.relX (Sp R))
  simp only [cubicHomogeneousEquation, Cubic.eqn, map_sub, map_add, map_mul, map_pow,
    PSpace.poly_X, PSpace.poly_C, Scheme.Hom.spCoord, RingHom.comp_apply, map_ofNat]
  rfl

private theorem cubicAffineEquation_chart (a b : R) :
    weierstrassChartCoordinates R (2 : Fin 3) (cubicAffineEquation a b) =
      PSpace.chartPoly (2 : Fin 3) (cubicHomogeneousEquation a b) := by
  rw [weierstrassChartCoordinates_eq_chartPoly_rename]
  have h₀ : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have h₁ : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  simp only [cubicAffineEquation, cubicHomogeneousEquation, map_sub, map_add, map_pow, map_mul,
    rename_X, rename_C, h₀, h₁, PSpace.chartPoly_X, PSpace.relRatio_self, one_pow, mul_one,
    map_ofNat, map_neg]
  ring

theorem cubicAffineChartIdeal (a b : R) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    (weierstrassCubicModel a b h6 hD).ideal.ideal (weierstrassPlaneChart R (2 : Fin 3)) =
      Ideal.span {weierstrassChartCoordinates R (2 : Fin 3) (cubicAffineEquation a b)} := by
  let D := weierstrassCubicModel a b h6 hD
  let U := weierstrassPlaneChart R 2
  refine Scheme.IdealSheafData.ideal_ext U.2 fun x hx => ?_
  rw [D.ideal.map_germOs_ideal U x hx, cubicAffineEquation_chart, D.stalk,
    ← cubicHomogeneousEquation_section (h6 := h6) (hD := hD)]
  change Ideal.span {PSpace.poly (cubicHomogeneousEquation a b) x} =
    (Ideal.span {PSpace.chartPoly 2 (cubicHomogeneousEquation a b)}).map
      ((Sp R ⨯ PSpace (Fin 3)).germOs (PSpace.relChart (Sp R) 2) x hx)
  rw [Ideal.map_span, Set.image_singleton,
    PSpace.poly_eq _ (cubicHomogeneousEquation_degree a b) x hx]
  exact Ideal.span_singleton_mul_left_unit
    (((PSpace.isUnit_relX (Sp R) (2 : Fin 3) x).mpr hx).pow 3) _

def cubicAffineChartInclusion (a b : R) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    Sp (MvPolynomial (Fin 2) R ⧸ Ideal.span {cubicAffineEquation a b}) ⟶
      (weierstrassCubicModel a b h6 hD).space.X :=
  weierstrassChartInclusion (weierstrassCubicModel a b h6 hD).ideal 2 _
    (cubicAffineChartIdeal a b h6 hD)

set_option backward.isDefEq.respectTransparency false in
instance (a b : R) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    IsOpenImmersion (cubicAffineChartInclusion a b h6 hD) := by
  unfold cubicAffineChartInclusion
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem cubicAffineChartInclusion_range (a b : R) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    Set.range (cubicAffineChartInclusion a b h6 hD) = (weierstrassCubicModel a b h6 hD).aff := by
  let D := weierstrassCubicModel a b h6 hD
  change Set.range (weierstrassChartInclusion D.ideal (2 : Fin 3) (cubicAffineEquation a b)
    (cubicAffineChartIdeal a b h6 hD)) = (D.aff : Set D.space.X)
  rw [← Scheme.Hom.coe_opensRange]
  exact congrArg SetLike.coe ((weierstrassChartInclusion_range D.ideal 2 _ _).trans
    (Scheme.Hom.comp_preimage ..).symm)

variable [IsNoetherianRing R]

def cubicAffineChartIso (a b : R) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    ((weierstrassCubicModel a b h6 hD).space.openSub (weierstrassCubicModel a b h6 hD).aff).X ≅
      Sp (MvPolynomial (Fin 2) R ⧸ Ideal.span {cubicAffineEquation a b}) := by
  let D := weierstrassCubicModel a b h6 hD
  exact IsOpenImmersion.isoOfRangeEq D.aff.ι (cubicAffineChartInclusion a b h6 hD)
    (D.aff.range_ι.trans (cubicAffineChartInclusion_range a b h6 hD).symm)

theorem cubicAffineChartIso_over (a b : R) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    (cubicAffineChartIso a b h6 hD).hom ≫
      Sp.map (algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span {cubicAffineEquation a b})) =
    ((weierstrassCubicModel a b h6 hD).space.openSub (weierstrassCubicModel a b h6 hD).aff).π := by
  let D := weierstrassCubicModel a b h6 hD
  have h := weierstrassChartInclusion_over D.ideal 2 _ (cubicAffineChartIdeal a b h6 hD)
  change cubicAffineChartInclusion a b h6 hD ≫ D.space.π = _ at h
  rw [← h, ← Category.assoc]
  unfold cubicAffineChartIso
  rw [IsOpenImmersion.isoOfRangeEq_hom_fac]

/-- The affine chart of the actual mixed-Tate cubic is the Weierstrass
affine family over the same coefficient scheme. -/
def cubicAffineSFTIso (a b : R) (h2 : IsUnit (2 : R)) (h6 : IsUnit (6 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    (weierstrassCubicModel a b h6 hD).space.openSub (weierstrassCubicModel a b h6 hD).aff ≅
      weierstrassAffineSFT a b h2 hD := by
  let e := cubicAffineRingEquiv a b h2
  let m := (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).symm
  let π : Sp (EllipticAffineRing a b) ⟶ Sp R :=
    Sp.map (algebraMap R (EllipticAffineRing a b))
  have hm : m.hom ≫ π =
      Sp.map (algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span {cubicAffineEquation a b})) := by
    change Sp.map e.symm.toRingHom ≫ Sp.map (algebraMap R (EllipticAffineRing a b)) = _
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext e.symm.commutes)
  refine SFT.isoMk ((cubicAffineChartIso a b h6 hD).trans m) ?_
  change ((cubicAffineChartIso a b h6 hD).hom ≫ m.hom) ≫ π = _
  rw [Category.assoc, hm]
  exact cubicAffineChartIso_over a b h6 hD

end Bertrand325

