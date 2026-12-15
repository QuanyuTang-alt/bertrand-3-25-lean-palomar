module

public import Bertrand325.KummerSmooth
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.FinCases

public noncomputable section

namespace Bertrand325
open LaurentPolynomial

variable {K : Type*} [CommRing K]

/-- The first suspension equation in the actual affine coordinate ring. -/
theorem kummerCoordinate_xy (a : K) :
    kummerCoordinate a 0 * kummerCoordinate a 1 =
      (kummerCoordinate a 2 - 1) * (kummerCoordinate a 2 - algebraMap K _ a) := by
  apply sub_eq_zero.mp
  have h : kummerEquation a ∈ kummerSuspensionIdeal a := Ideal.subset_span (by simp)
  simpa only [kummerEquation, map_sub, map_mul, map_one, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
    kummerCoordinate] using Ideal.Quotient.eq_zero_iff_mem.mpr h

/-- The base coordinate with its given inverse in the affine model. -/
@[expose] def kummerBaseUnit (a : K) : (KummerSuspensionRing a)ˣ where
  val := kummerCoordinate a 2
  inv := kummerCoordinate a 3
  val_inv := by
    apply sub_eq_zero.mp
    have h : (kummerUnitEquation : MvPolynomial (Fin 4) K) ∈ kummerSuspensionIdeal a :=
      Ideal.subset_span (by simp)
    simpa only [kummerUnitEquation, map_sub, map_mul, map_one, kummerCoordinate] using
      Ideal.Quotient.eq_zero_iff_mem.mpr h
  inv_val := by
    apply sub_eq_zero.mp
    have h : (kummerUnitEquation : MvPolynomial (Fin 4) K) ∈ kummerSuspensionIdeal a :=
      Ideal.subset_span (by simp)
    simpa only [kummerUnitEquation, map_sub, map_mul, map_one, kummerCoordinate, mul_comm] using
      Ideal.Quotient.eq_zero_iff_mem.mpr h

/-- Coordinate ring of the open chart `x ≠ 0`. -/
abbrev KummerXChart (a : K) := Localization.Away (kummerCoordinate a 0)

/-- Laurent coordinates for the two factors of the torus chart, with `z`
from the inner factor and `x` from the outer factor. -/
abbrev KummerTorusRing (K : Type*) [CommRing K] := LaurentPolynomial (LaurentPolynomial K)

private def kummerTorusCoordinates (a : K) : Fin 4 → KummerTorusRing K :=
  ![T 1, T (-1) * ((C (T 1) - 1) * (C (T 1) - algebraMap K _ a)), C (T 1), C (T (-1))]

/-- The coordinate-ring map obtained by solving for `y` in the torus chart. -/
def kummerToTorus (a : K) : KummerSuspensionRing a →ₐ[K] KummerTorusRing K :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (kummerTorusCoordinates a)) (by
    change kummerSuspensionIdeal a ≤ RingHom.ker (MvPolynomial.aeval (kummerTorusCoordinates a)).toRingHom
    apply Ideal.span_le.mpr
    intro p hp
    change p ∈ ({kummerEquation a, kummerUnitEquation} : Set (MvPolynomial (Fin 4) K)) at hp
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · apply RingHom.mem_ker.mpr
      simp [kummerEquation, kummerTorusCoordinates, ← mul_assoc]
    · have e : p = kummerUnitEquation := Set.mem_singleton_iff.mp h
      subst p
      apply RingHom.mem_ker.mpr
      rw [kummerUnitEquation, map_sub, map_mul, map_one]
      change (MvPolynomial.aeval (R := K) (kummerTorusCoordinates a)) (MvPolynomial.X 2) *
        (MvPolynomial.aeval (R := K) (kummerTorusCoordinates a)) (MvPolynomial.X 3) - 1 = 0
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      change C (T (1 : ℤ)) * C (T (-1)) - (1 : KummerTorusRing K) = 0
      rw [← map_mul, ← T_add]
      simp)

@[simp] private theorem kummerToTorus_coord (a : K) (i : Fin 4) :
    kummerToTorus a (kummerCoordinate a i) = kummerTorusCoordinates a i := by
  rw [kummerToTorus, kummerCoordinate, Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  exact MvPolynomial.aeval_X _ _

private theorem kummerToTorus_isUnit_x (a : K) : IsUnit (kummerToTorus a (kummerCoordinate a 0)) := by
  rw [kummerToTorus_coord]
  exact isUnit_T 1

/-- The map to the torus coordinate ring, extended through localization. -/
def kummerXChartToTorus (a : K) : KummerXChart a →ₐ[K] KummerTorusRing K :=
  IsLocalization.Away.liftAlgHom (kummerCoordinate a 0) (kummerToTorus_isUnit_x a)

@[simp] private theorem kummerXChartToTorus_coord (a : K) (i : Fin 4) :
    kummerXChartToTorus a (algebraMap (KummerSuspensionRing a) (KummerXChart a)
      (kummerCoordinate a i)) = kummerTorusCoordinates a i := by
  rw [kummerXChartToTorus, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  exact kummerToTorus_coord a i

private def kummerChartXUnit (a : K) : (KummerXChart a)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := KummerXChart a) (kummerCoordinate a 0)).unit

private def kummerChartZUnit (a : K) : (KummerXChart a)ˣ :=
  (kummerBaseUnit a).map (algebraMap (KummerSuspensionRing a) (KummerXChart a)).toMonoidHom

@[simp] private theorem kummerChartXUnit_val (a : K) : (kummerChartXUnit a : KummerXChart a) =
    algebraMap (KummerSuspensionRing a) (KummerXChart a) (kummerCoordinate a 0) :=
  IsUnit.unit_spec _

private def kummerChartBaseMap (a : K) : LaurentPolynomial K →+* KummerXChart a :=
  eval₂ (algebraMap K (KummerXChart a)) (kummerChartZUnit a)

/-- The inverse map on Laurent coordinates, defined using the two units on
`x ≠ 0`. -/
def kummerTorusToXChart (a : K) : KummerTorusRing K →ₐ[K] KummerXChart a where
  toRingHom := eval₂ (kummerChartBaseMap a) (kummerChartXUnit a)
  commutes' r := by
    change eval₂ (kummerChartBaseMap a) (kummerChartXUnit a) (C (C r)) = _
    rw [eval₂_C]
    exact eval₂_C _ _ _

private theorem kummer_affine_y (a : K) :
    (↑(kummerChartXUnit a)⁻¹ : KummerXChart a) *
      ((algebraMap (KummerSuspensionRing a) (KummerXChart a) (kummerCoordinate a 2) - 1) *
      (algebraMap (KummerSuspensionRing a) (KummerXChart a) (kummerCoordinate a 2) -
        algebraMap K (KummerXChart a) a)) =
      algebraMap (KummerSuspensionRing a) (KummerXChart a) (kummerCoordinate a 1) := by
  have h := congrArg (algebraMap (KummerSuspensionRing a) (KummerXChart a)) (kummerCoordinate_xy a)
  rw [map_mul, map_mul, map_sub, map_sub, map_one,
    ← IsScalarTower.algebraMap_apply K (KummerSuspensionRing a) (KummerXChart a)] at h
  rw [← h, ← kummerChartXUnit_val, ← mul_assoc, Units.inv_mul, one_mul]

private theorem kummerTorusToXChart_coord (a : K) (i : Fin 4) :
    kummerTorusToXChart a (kummerTorusCoordinates a i) =
      algebraMap (KummerSuspensionRing a) (KummerXChart a) (kummerCoordinate a i) := by
  fin_cases i
  · change eval₂ _ (kummerChartXUnit a) (T 1) =
      algebraMap (KummerSuspensionRing a) (KummerXChart a) (kummerCoordinate a 0)
    rw [eval₂_T, zpow_one, kummerChartXUnit_val]
  · change kummerTorusToXChart a
      (T (-1) * ((C (T 1) - 1) * (C (T 1) - algebraMap K (KummerTorusRing K) a))) =
      algebraMap (KummerSuspensionRing a) (KummerXChart a) (kummerCoordinate a 1)
    rw [map_mul, map_mul, map_sub, map_sub, map_one, AlgHom.commutes]
    change eval₂ _ (kummerChartXUnit a) (T (-1)) *
      ((eval₂ (kummerChartBaseMap a) (kummerChartXUnit a) (C (T 1)) - 1) *
        (eval₂ (kummerChartBaseMap a) (kummerChartXUnit a) (C (T 1)) - algebraMap K _ a)) = _
    simp only [eval₂_C, eval₂_T, zpow_neg_one, kummerChartBaseMap, zpow_one]
    exact kummer_affine_y a
  · change eval₂ (kummerChartBaseMap a) (kummerChartXUnit a) (C (T 1)) = _
    rw [eval₂_C]
    simp only [kummerChartBaseMap, eval₂_T, zpow_one]
    rfl
  · change eval₂ (kummerChartBaseMap a) (kummerChartXUnit a) (C (T (-1))) = _
    rw [eval₂_C]
    simp only [kummerChartBaseMap, eval₂_T, zpow_neg_one]
    rfl

private theorem laurent_ringHom_ext {R S : Type*} [CommRing R] [CommRing S]
    {f g : LaurentPolynomial R →+* S} (hC : ∀ r, f (C r) = g (C r))
    (hT : f (T 1) = g (T 1)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
  apply Polynomial.ringHom_ext
  · simpa only [RingHom.comp_apply, algebraMap_eq_toLaurent, Polynomial.toLaurent_C] using hC
  · simpa only [RingHom.comp_apply, algebraMap_eq_toLaurent, Polynomial.toLaurent_X] using hT

/-- Algebraic identification of the open affine chart `x ≠ 0` with the product
of the two punctured affine lines. -/
def kummerXChartEquivTorus (a : K) : KummerXChart a ≃ₐ[K] KummerTorusRing K := by
  refine AlgEquiv.ofAlgHom (kummerXChartToTorus a) (kummerTorusToXChart a) ?_ ?_
  · apply AlgHom.toRingHom_injective
    have hbase : (kummerXChartToTorus a).toRingHom.comp (kummerChartBaseMap a) = C := by
      apply laurent_ringHom_ext
      · intro r
        change kummerXChartToTorus a (eval₂ (algebraMap K (KummerXChart a))
          (kummerChartZUnit a) (C r)) = C (C r)
        rw [eval₂_C, AlgHom.commutes]
        rfl
      · simp only [RingHom.comp_apply, kummerChartBaseMap, eval₂_T, zpow_one]
        change kummerXChartToTorus a (algebraMap (KummerSuspensionRing a) (KummerXChart a)
          (kummerCoordinate a 2)) = C (T 1)
        exact kummerXChartToTorus_coord a 2
    apply laurent_ringHom_ext
    · intro r
      change kummerXChartToTorus a (eval₂ (kummerChartBaseMap a) (kummerChartXUnit a) (C r)) = C r
      rw [eval₂_C]
      exact RingHom.congr_fun hbase r
    · change kummerXChartToTorus a (eval₂ (kummerChartBaseMap a) (kummerChartXUnit a) (T 1)) = T 1
      rw [eval₂_T, zpow_one, kummerChartXUnit_val]
      exact kummerXChartToTorus_coord a 0
  · have hg : (kummerTorusToXChart a).comp (kummerToTorus a) =
        IsScalarTower.toAlgHom K (KummerSuspensionRing a) (KummerXChart a) := by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change kummerTorusToXChart a (kummerToTorus a (kummerCoordinate a i)) = _
      rw [kummerToTorus_coord]
      exact kummerTorusToXChart_coord a i
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (kummerCoordinate a 0))
    apply RingHom.ext
    intro x
    change kummerTorusToXChart a (kummerXChartToTorus a (algebraMap _ _ x)) = algebraMap _ _ x
    rw [kummerXChartToTorus, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact DFunLike.congr_fun hg x

end Bertrand325
