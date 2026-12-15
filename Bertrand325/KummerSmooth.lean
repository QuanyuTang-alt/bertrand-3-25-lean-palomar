module

public import Bertrand325.KummerSuspension
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325
open MvPolynomial

/-- The coordinate ideal in the four-variable model of the Kummer suspension. -/
def kummerSuspensionIdeal {K : Type*} [CommRing K] (a : K) : Ideal (MvPolynomial (Fin 4) K) :=
  Ideal.span {kummerEquation a, kummerUnitEquation}

/-- The actual coordinate ring of `xy = (z-1)(z-a), zt = 1`. -/
abbrev KummerSuspensionRing {K : Type*} [CommRing K] (a : K) :=
  MvPolynomial (Fin 4) K ⧸ kummerSuspensionIdeal a

/-- The chosen coordinates on the suspension. -/
def kummerCoordinate {K : Type*} [CommRing K] (a : K) (i : Fin 4) : KummerSuspensionRing a :=
  Ideal.Quotient.mk (kummerSuspensionIdeal a) (X i)

/-- Lift a solution of the two suspension equations through a square-zero ideal.
The explicit right inverse for the first Jacobian row comes from
`(2z-1-a)^2 - 4xy = (a-1)^2` modulo the first equation. -/
theorem kummer_lift_equations {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    {a : K} (ha : IsUnit (a - 1)) (I : Ideal B) (hI : I ^ 2 = ⊥) (v : Fin 4 → B ⧸ I)
    (hF : v 0 * v 1 - (v 2 - 1) * (v 2 - algebraMap K (B ⧸ I) a) = 0)
    (hG : v 2 * v 3 - 1 = 0) :
    ∃ w : Fin 4 → B, (∀ i, Ideal.Quotient.mk I (w i) = v i) ∧
      w 0 * w 1 - (w 2 - 1) * (w 2 - algebraMap K B a) = 0 ∧ w 2 * w 3 - 1 = 0 := by
  classical
  let q := Ideal.Quotient.mk I
  choose u hu using fun i ↦ Ideal.Quotient.mk_surjective (I := I) (v i)
  let x := u 0
  let y := u 1
  let z := u 2
  let t := u 3
  let A := algebraMap K B a
  let U := (ha.map (algebraMap K B)).unit
  have hU : (U : B) = A - 1 := by
    show (ha.map (algebraMap K B)).unit.val = algebraMap K B a - 1
    rw [IsUnit.unit_spec, map_sub, map_one]
  let C := (↑(U⁻¹) : B) ^ 2
  have hC : C * (A - 1) ^ 2 = 1 := by
    rw [← hU]
    change (↑(U⁻¹) : B) ^ 2 * (↑U : B) ^ 2 = 1
    rw [← mul_pow, Units.inv_mul, one_pow]
  let F := x * y - (z - 1) * (z - A)
  let d := 2 * z - 1 - A
  have hf : q F = 0 := by
    dsimp only [F, x, y, z, A, q]
    simp only [map_sub, map_mul, hu, map_one, Ideal.Quotient.mk_algebraMap]
    exact hF
  have hsq (b : B) (hb : q b = 0) : b ^ 2 = 0 := by
    have hh : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hb
    have h := Ideal.mul_mem_mul hh hh
    rw [← pow_two, ← pow_two, hI, Ideal.mem_bot] at h
    exact h
  have hF2 := hsq F hf
  let x' := x + 4 * C * x * F
  let z' := z + C * d * F
  have hqx : q x' = v 0 := by simpa [x', hf, x] using (hu 0)
  have hqz : q z' = v 2 := by simpa [z', hf, z] using (hu 2)
  have hF' : x' * y - (z' - 1) * (z' - A) = 0 := by
    calc
      _ = (1 - C * (A - 1) ^ 2) * F + (4 * C - C ^ 2 * d ^ 2) * F ^ 2 := by
        dsimp only [x', z', d, F]
        ring
      _ = 0 := by rw [hC, hF2]; ring
  let G := z' * t - 1
  have hg : q G = 0 := by
    change q (z' * t - 1) = 0
    rw [map_sub, map_mul, hqz, hu 3, map_one]
    exact hG
  let t' := t - t * G
  have hqt : q t' = v 3 := by simpa [t', hg, t] using (hu 3)
  have hG' : z' * t' - 1 = 0 := by
    calc
      _ = -(G ^ 2) := by dsimp only [t', G]; ring
      _ = 0 := by rw [hsq G hg, neg_zero]
  refine ⟨![x', y, z', t'], ?_, hF', hG'⟩
  intro i
  fin_cases i
  · exact hqx
  · exact hu 1
  · exact hqz
  · exact hqt

/-- The affine Kummer suspension is smooth over its field of definition. This
certifies the infinitesimal lifting property for its coordinate ring; it does not
identify its Betti, de Rham or étale cohomology. -/
theorem kummerSuspension_smooth_of_isUnit {K : Type*} [CommRing K] {a : K} (ha : IsUnit (a - 1)) :
    Algebra.Smooth K (KummerSuspensionRing a) := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_,
    Algebra.FinitePresentation.quotient (Submodule.fg_span (by simp))⟩
  intro B _ _ I hI f
  let d := Ideal.Quotient.mkₐ K (kummerSuspensionIdeal a)
  let v : Fin 4 → B ⧸ I := fun i ↦ f (kummerCoordinate a i)
  have hvanish (p : MvPolynomial (Fin 4) K) (hp : p ∈ kummerSuspensionIdeal a) :
      aeval v p = 0 := by
    have he : aeval v = f.comp d := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [v, d, kummerCoordinate]
    rw [he, AlgHom.comp_apply]
    change f (Ideal.Quotient.mk _ p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have hF := hvanish (kummerEquation a) (Ideal.subset_span (by simp))
  have hG := hvanish kummerUnitEquation (Ideal.subset_span (by simp))
  have hF' : v 0 * v 1 - (v 2 - 1) * (v 2 - algebraMap K (B ⧸ I) a) = 0 := by
    simpa [kummerEquation] using hF
  have hG' : v 2 * v 3 - 1 = 0 := by simpa [kummerUnitEquation] using hG
  obtain ⟨w, hw, hwF, hwG⟩ := kummer_lift_equations ha I hI v hF' hG'
  let g : KummerSuspensionRing a →ₐ[K] B := Ideal.Quotient.liftₐ _ (aeval w) (by
    change kummerSuspensionIdeal a ≤ RingHom.ker (aeval w).toRingHom
    apply Ideal.span_le.mpr
    intro p hp
    change p ∈ ({kummerEquation a, kummerUnitEquation} : Set (MvPolynomial (Fin 4) K)) at hp
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · exact RingHom.mem_ker.mpr (by simpa [kummerEquation] using hwF)
    · have e : p = kummerUnitEquation := Set.mem_singleton_iff.mp h
      subst p
      exact RingHom.mem_ker.mpr (by simpa [kummerUnitEquation] using hwG))
  refine ⟨g, ?_⟩
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change Ideal.Quotient.mk I (g (d (X i))) = v i
  change Ideal.Quotient.mk I (aeval w (X i)) = v i
  rw [aeval_X]
  exact hw i

theorem kummerSuspension_smooth {K : Type*} [Field K] {a : K} (ha : a ≠ 1) :
    Algebra.Smooth K (KummerSuspensionRing a) :=
  kummerSuspension_smooth_of_isUnit (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha))

section Universal

variable (K : Type*) [CommRing K]

/-- The parameter line with the endpoints zero and one removed. -/
abbrev KummerParameterRing := Localization.Away (Polynomial.X * (Polynomial.X - 1) : (Polynomial K))

/-- The universal second endpoint, in the base ring of the family. -/
def universalKummerEndpoint : KummerParameterRing K :=
  algebraMap (Polynomial K) (KummerParameterRing K) Polynomial.X

/-- The endpoint and its difference from one are units on the actual base. -/
theorem universalKummerEndpoint_units : IsUnit (universalKummerEndpoint K) ∧
    IsUnit (universalKummerEndpoint K - 1) := by
  have h : IsUnit (universalKummerEndpoint K * (universalKummerEndpoint K - 1)) := by
    have h₀ := IsLocalization.Away.algebraMap_isUnit (S := KummerParameterRing K)
      (Polynomial.X * (Polynomial.X - 1) : Polynomial K)
    rw [map_mul (algebraMap (Polynomial K) (KummerParameterRing K)),
      map_sub (algebraMap (Polynomial K) (KummerParameterRing K)),
      map_one (algebraMap (Polynomial K) (KummerParameterRing K))] at h₀
    exact h₀
  exact ⟨isUnit_of_dvd_unit (dvd_mul_right _ _) h,
    isUnit_of_dvd_unit (dvd_mul_left _ _) h⟩

/-- The universal suspension is smooth over the parameter line, not merely
smooth at individual complex points. -/
theorem universalKummerSuspension_smooth :
    Algebra.Smooth (KummerParameterRing K) (KummerSuspensionRing (universalKummerEndpoint K)) :=
  kummerSuspension_smooth_of_isUnit (universalKummerEndpoint_units K).2

end Universal

end Bertrand325
