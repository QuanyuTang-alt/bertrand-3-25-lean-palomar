module

public import Bertrand325.KummerAffineChartRing
public import Mathlib.Algebra.Polynomial.AlgebraMap

public noncomputable section

namespace Bertrand325

open LaurentPolynomial

variable {K : Type*} [CommRing K]

/-- The equation of the two marked endpoints on \(\mathbb G_m\). -/
@[expose] def kummerMarkEquation (a : K) : LaurentPolynomial K :=
  (T 1 - 1) * (T 1 - algebraMap K (LaurentPolynomial K) a)

/-- The coordinate ring of the scheme of marked endpoints. -/
abbrev KummerMarkedRing (a : K) :=
  LaurentPolynomial K ⧸ Ideal.span {kummerMarkEquation a}

/-- Quotient map to the algebraic scheme of endpoints. -/
@[expose] def kummerMark (a : K) : LaurentPolynomial K →ₐ[K] KummerMarkedRing a :=
  Ideal.Quotient.mkₐ K _

theorem kummerMark_surjective (a : K) : Function.Surjective (kummerMark a) :=
  Ideal.Quotient.mkₐ_surjective K _

private def kummerMarkedZUnit (a : K) : (KummerMarkedRing a)ˣ :=
  ((isUnit_T (R := K) 1).unit).map (kummerMark a).toRingHom.toMonoidHom

private theorem kummerMarkedZUnit_val (a : K) :
    (↑(kummerMarkedZUnit a) : KummerMarkedRing a) = kummerMark a (T 1) :=
  congrArg (kummerMark a) (IsUnit.unit_spec _)

private theorem kummerMark_relation (a : K) :
    ((↑(kummerMarkedZUnit a) : KummerMarkedRing a) - 1) *
      ((↑(kummerMarkedZUnit a) : KummerMarkedRing a) - algebraMap K _ a) = 0 := by
  have h : kummerMark a (kummerMarkEquation a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [kummerMarkEquation, map_mul, map_sub, map_one, AlgHom.commutes,
    kummerMarkedZUnit_val] using h

private def kummerVerticalZUnit (a : K) : (Polynomial (KummerMarkedRing a))ˣ :=
  (kummerMarkedZUnit a).map (Polynomial.C (R := KummerMarkedRing a)).toMonoidHom

private def kummerVerticalCoordinates (a : K) : Fin 4 → Polynomial (KummerMarkedRing a) :=
  ![Polynomial.X, 0, ↑(kummerVerticalZUnit a), ↑(kummerVerticalZUnit a)⁻¹]

/-- The coordinate pullback along the vertical affine line over the marked
scheme, obtained by setting \(y=0\) and retaining \(x\) as the free variable. -/
def kummerVerticalMap (a : K) : KummerSuspensionRing a →ₐ[K] Polynomial (KummerMarkedRing a) :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (kummerVerticalCoordinates a)) (by
    change kummerSuspensionIdeal a ≤
      RingHom.ker (MvPolynomial.aeval (kummerVerticalCoordinates a)).toRingHom
    apply Ideal.span_le.mpr
    intro p hp
    change p ∈ ({kummerEquation a, kummerUnitEquation} : Set (MvPolynomial (Fin 4) K)) at hp
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · apply RingHom.mem_ker.mpr
      have e := congrArg (Polynomial.C (R := KummerMarkedRing a)) (kummerMark_relation a)
      rw [map_mul, map_sub, map_sub, map_one, map_zero] at e
      have hbase : Polynomial.C (algebraMap K (KummerMarkedRing a) a) =
          algebraMap K (Polynomial (KummerMarkedRing a)) a :=
        (IsScalarTower.algebraMap_apply K (KummerMarkedRing a) (Polynomial (KummerMarkedRing a)) a).symm
      rw [hbase] at e
      have h' : (↑(kummerVerticalZUnit a) - 1) *
          (↑(kummerVerticalZUnit a) - algebraMap K (Polynomial (KummerMarkedRing a)) a) = 0 := e
      change MvPolynomial.aeval (kummerVerticalCoordinates a) (kummerEquation a) = 0
      simp [kummerEquation, kummerVerticalCoordinates]
      rw [hbase]
      exact h'
    · have e : p = kummerUnitEquation := Set.mem_singleton_iff.mp h
      subst p
      apply RingHom.mem_ker.mpr
      change MvPolynomial.aeval (kummerVerticalCoordinates a)
        (kummerUnitEquation (K := K)) = 0
      simp [kummerUnitEquation, kummerVerticalCoordinates])

private theorem kummerVerticalMap_coord (a : K) (i : Fin 4) :
    kummerVerticalMap a (kummerCoordinate a i) = kummerVerticalCoordinates a i := by
  rw [kummerVerticalMap, kummerCoordinate, Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  exact MvPolynomial.aeval_X _ _

/-- The vertical morphism takes the first coordinate to the free
polynomial variable. -/
theorem kummerVerticalMap_x (a : K) :
    kummerVerticalMap a (kummerCoordinate a 0) = Polynomial.X := by
  rw [kummerVerticalMap_coord]
  rfl

/-- The second coordinate vanishes on the vertical affine line. -/
theorem kummerVerticalMap_y (a : K) :
    kummerVerticalMap a (kummerCoordinate a 1) = 0 := by
  rw [kummerVerticalMap_coord]
  rfl

/-- The marked point remains the \(z\) coordinate on the vertical chart. -/
theorem kummerVerticalMap_z (a : K) :
    kummerVerticalMap a (kummerCoordinate a 2) = Polynomial.C (kummerMark a (T 1)) := by
  rw [kummerVerticalMap_coord]
  exact congrArg Polynomial.C (kummerMarkedZUnit_val a)

end Bertrand325
