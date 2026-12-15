module

public import Bertrand325.WeierstrassProjectiveSNC
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry Polynomial nonZeroDivisors

variable {R : Type} [CommRing R]

/-- The monic equation in y stays a non-zero-divisor over arbitrary coefficients. -/
theorem ellipticAffineEquation_regular (a b : R) :
    ellipticAffineEquation a b ∈ (MvPolynomial (Fin 2) R)⁰ := by
  let e := weierstrassInfinityCoordinates R
  have he : e (ellipticAffineEquation a b) =
      Polynomial.X ^ 2 - Polynomial.C
        (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    simp only [e, ellipticAffineEquation, map_sub, map_pow, map_add, map_mul,
      weierstrassInfinityCoordinates_x, weierstrassInfinityCoordinates_z,
      weierstrassInfinityCoordinates_C]
  have hreg : e (ellipticAffineEquation a b) ∈ ((R[X])[X])⁰ := by
    rw [he]
    exact (Polynomial.monic_X_pow_sub_C _ (show 2 ≠ 0 by decide)).mem_nonZeroDivisors
  rw [mem_nonZeroDivisors_iff_right] at hreg ⊢
  intro v hv
  apply e.injective
  rw [map_zero]
  apply hreg
  rw [← map_mul, hv, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The punctured smooth model has relative dimension one. Its regular principal
equation drops the relative dimension by exactly one. -/
theorem weierstrassAffine_rdim (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) (p : Sp (EllipticAffineRing a b)) :
    (Sp.map (algebraMap R (EllipticAffineRing a b))).rdim p = 1 := by
  let C := MvPolynomial (Fin 2) R
  let f := ellipticAffineEquation a b
  let J := Ideal.span {f}
  let i := Sp.map (Ideal.Quotient.mk J)
  let π := Sp.map (MvPolynomial.C (R := R) (σ := Fin 2))
  let τ := Sp.map (algebraMap R (EllipticAffineRing a b))
  haveI hcl : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hπ : i ≫ π = τ := by
    change Sp.map (Ideal.Quotient.mk J) ≫ Sp.map (MvPolynomial.C (R := R) (σ := Fin 2)) = _
    rw [← Sp.map_comp]
    rfl
  haveI hSmooth : Smooth τ := by
    change Smooth (Sp.map (algebraMap R (EllipticAffineRing a b)))
    rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (ellipticAffine_smooth h2 hD)
  have hchart := Sp.chart_mvPolynomial (i p)
  have hdim : π.rdim (i p) = 2 := by
    simpa using hchart.rdim
  have hsm : (i ≫ π).SmoothAt p := by
    rw [hπ]
    exact τ.smoothAt p
  have hker : i.ker.stalk (i p) = Ideal.span {Sp.raw f (i p)} := by
    change (Sp.map (Ideal.Quotient.mk J)).ker.stalk (i p) = _
    rw [Sp.ker_mk, Sp.stalk_ideal, Ideal.map_span, Set.image_singleton, Sp.raw_apply]
  have hnonempty : i.ker.stalk (i p) ≠ ⊥ := by
    intro h
    have hz : Sp.raw f (i p) = 0 := by
      have hm : Sp.raw f (i p) ∈ i.ker.stalk (i p) := by
        rw [hker]
        exact Ideal.subset_span (Set.mem_singleton _)
      rwa [h, Ideal.mem_bot] at hm
    have hreg : algebraMap C (Localization.AtPrime (i p).asIdeal) f ∈
        (Localization.AtPrime (i p).asIdeal)⁰ :=
      IsLocalization.nonZeroDivisors_le_comap (i p).asIdeal.primeCompl
        (S := Localization.AtPrime (i p).asIdeal) (ellipticAffineEquation_regular a b)
    apply nonZeroDivisors.ne_zero hreg
    have he : (Sp.osEquiv (i p)) (Sp.raw f (i p)) = (Sp.osEquiv (i p)) 0 :=
      congrArg (Sp.osEquiv (i p)) hz
    rw [Sp.osEquiv_raw, map_zero] at he
    exact he
  have hlt : (i ≫ π).rdim p < 2 := by
    obtain ⟨t, ht, htker⟩ := hsm.exists_coord_closed hchart.smoothAt
    have hr := ht.rdim_closed htker
    change π.rdim (i p) = (i ≫ π).rdim p +
      Nat.card (Fin (π.rdim (i p) - (i ≫ π).rdim p)) at hr
    rw [Nat.card_fin] at hr
    by_contra! h
    have hempty : Set.range t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨n, rfl⟩
      have hn := n.isLt
      omega
    exact hnonempty (by rw [htker, hempty, Ideal.span_empty])
  have hker' : i.ker.stalk (i p) = Ideal.span (Set.range (fun _ : Unit => Sp.raw f (i p))) := by
    rw [hker, Set.range_const]
  have hcoord := Scheme.Hom.coord_of_closed hsm hchart.smoothAt hker' (by
    rw [hdim]
    simpa using hlt)
  have hr := hcoord.rdim_closed hker'
  change π.rdim (i p) = (i ≫ π).rdim p + Nat.card Unit at hr
  rw [hdim, hπ] at hr
  norm_num at hr
  omega

theorem weierstrassInfinity_rdim (a b : R) (p : Sp (EllipticInfinityRing a b)) :
    (Sp.map (algebraMap R (EllipticInfinityRing a b))).rdim p = 1 := by
  let S := EllipticInfinityRing a b
  let m := Sp.map (algebraMap (R[X]) S)
  let π := Sp.map (Polynomial.C (R := R))
  haveI hm : Etale m :=
    (Sp.etale_map_iff _).mpr (RingHom.etale_algebraMap.mpr (ellipticInfinity_etale a b))
  haveI hπ : Smooth π := by
    change Smooth (Sp.map (Polynomial.C (R := R)))
    rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr
      (show Algebra.Smooth R (R[X]) from ⟨inferInstance, inferInstance⟩)
  have hcomp : m ≫ π = Sp.map (algebraMap R S) := by
    change Sp.map (algebraMap (R[X]) S) ≫ Sp.map Polynomial.C = _
    rw [← Sp.map_comp, IsScalarTower.algebraMap_eq R (R[X]) S]
    rfl
  rw [← hcomp, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]
  simpa using (Sp.chart_polynomial (m p)).rdim

theorem weierstrassProjectiveStructure_rdim (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) (p : weierstrassProjectiveScheme a b) :
    (weierstrassProjectiveStructure a b).rdim p = 1 := by
  haveI hπ : Smooth (weierstrassProjectiveStructure a b) :=
    weierstrassProjectiveStructure_smooth a b h2 hD
  rcases weierstrassProjective_exists_affine_or_infinity a b p with ha | hi
  · obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp ha
    have hr := Scheme.Hom.rdim_comp (weierstrassAffineChartInclusion a b)
      (weierstrassProjectiveStructure a b) q
    rw [Scheme.Hom.rdim_of_etale (weierstrassAffineChartInclusion a b), zero_add,
      weierstrassAffineChartInclusion_over,
      weierstrassAffine_rdim a b h2 hD q] at hr
    exact hr.symm
  · obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp hi
    have hr := Scheme.Hom.rdim_comp (weierstrassInfinityProjectiveInclusion a b)
      (weierstrassProjectiveStructure a b) q
    rw [Scheme.Hom.rdim_of_etale (weierstrassInfinityProjectiveInclusion a b), zero_add,
      weierstrassInfinityProjectiveInclusion_over,
      weierstrassInfinity_rdim] at hr
    exact hr.symm

end Bertrand325
