module

public import Bertrand325.KummerMarkedAlgebra
public import Bertrand325.KummerSurfaceMaps
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Spectrum.Prime.RingHom

public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory LaurentPolynomial

variable {K : Type*} [CommRing K]

/-- The actual closed marked scheme on the Laurent line. -/
abbrev kummerMarkedScheme (a : K) : Scheme := Spec (.of (KummerMarkedRing a))

/-- Inclusion of the marked scheme into the original punctured line. -/
def kummerMarkedInclusion (a : K) : kummerMarkedScheme a ⟶ kummerPuncturedLine K :=
  Spec.map (CommRingCat.ofHom (kummerMark a).toRingHom)

instance (a : K) : IsClosedImmersion (kummerMarkedInclusion a) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (kummerMark a).toRingHom)
    (kummerMark_surjective a)

/-- The image of the marked closed immersion is the zero locus of its defining equation. -/
theorem kummerMarkedInclusion_range (a : K) :
    Set.range (kummerMarkedInclusion a) =
      PrimeSpectrum.zeroLocus ({kummerMarkEquation a} : Set (LaurentPolynomial K)) := by
  change Set.range (PrimeSpectrum.comap (kummerMark a).toRingHom) = _
  rw [range_comap_of_surjective _ _ (kummerMark_surjective a)]
  have e : RingHom.ker (kummerMark a).toRingHom = Ideal.span {kummerMarkEquation a} := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [e, PrimeSpectrum.zeroLocus_span]

/-- The actual vertical affine line over the closed marked scheme. -/
abbrev kummerVerticalScheme (a : K) : Scheme := Spec (.of (Polynomial (KummerMarkedRing a)))

/-- The vertical morphism into the suspension scheme. -/
def kummerVerticalInclusion (a : K) : kummerVerticalScheme a ⟶ kummerSurface a :=
  Spec.map (CommRingCat.ofHom (kummerVerticalMap a).toRingHom)

/-- Each point of the suspension either lies in the principal torus chart
or lies over the closed marked scheme on the base. -/
theorem kummerSurface_cover (a : K) (x : kummerSurface a) :
    kummerSurfaceProjection a x ∈ Set.range (kummerMarkedInclusion a) ∨
      x ∈ Set.range (kummerTorusIncl a) := by
  by_cases hx : kummerCoordinate a 0 ∈ x.asIdeal
  · left
    rw [kummerMarkedInclusion_range]
    change PrimeSpectrum.comap
      (eval₂ (algebraMap K (KummerSuspensionRing a)) (kummerBaseUnit a)) x ∈
      PrimeSpectrum.zeroLocus ({kummerMarkEquation a} : Set (LaurentPolynomial K))
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change eval₂ (algebraMap K (KummerSuspensionRing a))
      (kummerBaseUnit a) (kummerMarkEquation a) ∈ x.asIdeal
    rw [kummerMarkEquation, map_mul, map_sub, map_sub, map_one, eval₂_T, zpow_one]
    change (kummerCoordinate a 2 - 1) * (kummerCoordinate a 2 -
        eval₂ (algebraMap K (KummerSuspensionRing a)) (kummerBaseUnit a) (C a)) ∈ x.asIdeal
    rw [eval₂_C, ← kummerCoordinate_xy]
    exact x.asIdeal.mul_mem_right _ hx
  · right
    have h : x ∈ (kummerOpenX_incl a).opensRange := by
      rw [kummerOpenX_incl_range]
      exact hx
    change x ∈ Set.range (kummerOpenX_incl a) at h
    obtain ⟨y, hy⟩ := h
    let e := kummerOpenXTorusIso a
    refine ⟨e.inv y, ?_⟩
    change (e.hom ≫ kummerOpenX_incl a) (e.inv y) = x
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply e.inv e.hom, e.inv_hom_id]
    exact hy

end Bertrand325
