module

public import Bertrand325.KummerSmooth
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.OpenImmersion

@[expose] public noncomputable section

namespace Bertrand325
open AlgebraicGeometry CategoryTheory

variable {K : Type*} [CommRing K]

/-- The affine scheme cut out by the two suspension equations. -/
abbrev kummerSurface (a : K) : Scheme := Spec (.of (KummerSuspensionRing a))

/-- Structural morphism of the suspension scheme over its coefficient ring. -/
def kummerSurfaceBase (a : K) : kummerSurface a ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (KummerSuspensionRing a)))

instance (a : K) : IsAffine (kummerSurface a) :=
  inferInstanceAs (IsAffine (Spec (.of (KummerSuspensionRing a))))

instance (a : K) : QuasiCompact (kummerSurfaceBase a) := by
  unfold kummerSurfaceBase
  infer_instance

instance (a : K) : IsSeparated (kummerSurfaceBase a) := by
  unfold kummerSurfaceBase
  infer_instance

/-- The actual affine surface over a base where the endpoints are distinct
is a smooth scheme morphism. -/
theorem kummerSurfaceBase_smooth {a : K} (ha : IsUnit (a - 1)) : Smooth (kummerSurfaceBase a) := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (KummerSuspensionRing a))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr (kummerSuspension_smooth_of_isUnit ha)

/-- The actual universal Kummer suspension is smooth over the punctured
parameter scheme. -/
theorem universalKummerSurfaceBase_smooth (K : Type*) [CommRing K] :
    Smooth (kummerSurfaceBase (universalKummerEndpoint K)) :=
  kummerSurfaceBase_smooth (universalKummerEndpoint_units K).2

/-- The open subscheme on which the first suspension coordinate is invertible. -/
abbrev kummerOpenX (a : K) : Scheme := Spec (.of (Localization.Away (kummerCoordinate a 0)))

/-- Inclusion of the scheme chart `x ≠ 0`. -/
def kummerOpenX_incl (a : K) : kummerOpenX a ⟶ kummerSurface a :=
  Spec.map (CommRingCat.ofHom (algebraMap (KummerSuspensionRing a)
    (Localization.Away (kummerCoordinate a 0))))

instance (a : K) : IsOpenImmersion (kummerOpenX_incl a) := by
  exact Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of (KummerSuspensionRing a)) (kummerCoordinate a 0)

/-- The inclusion of the scheme chart has exactly the principal open range. -/
theorem kummerOpenX_incl_range (a : K) :
    (kummerOpenX_incl a).opensRange = PrimeSpectrum.basicOpen (kummerCoordinate a 0) := by
  exact Scheme.Hom.opensRange_localizationAway
    (R := CommRingCat.of (KummerSuspensionRing a)) (kummerCoordinate a 0)

/-- The Kummer suspension scheme in the category of separated, finite-type
schemes over its ring of definition. -/
def kummerSurfaceSchFT {a : K} (ha : IsUnit (a - 1)) : SchFT K where
  X := kummerSurface a
  π := kummerSurfaceBase a
  sft := by
    have : Smooth (kummerSurfaceBase a) := kummerSurfaceBase_smooth ha
    exact {}

instance {a : K} (ha : IsUnit (a - 1)) : IsAffine (kummerSurfaceSchFT ha).X :=
  inferInstanceAs (IsAffine (kummerSurface a))

theorem kummerSurfaceSchFT_smooth {a : K} (ha : IsUnit (a - 1)) :
    Smooth (kummerSurfaceSchFT ha).π := kummerSurfaceBase_smooth ha

/-- The principal chart as a finite-type scheme over the base. -/
def kummerOpenXSchFT {a : K} (ha : IsUnit (a - 1)) : SchFT K where
  X := kummerOpenX a
  π := kummerOpenX_incl a ≫ (kummerSurfaceSchFT ha).π
  sft := by
    change IsSFT (kummerOpenX_incl a ≫ kummerSurfaceBase a)
    have : QuasiCompact (kummerOpenX_incl a) := by
      unfold kummerOpenX_incl
      infer_instance
    have : Smooth (kummerSurfaceBase a) := kummerSurfaceBase_smooth ha
    exact {}

/-- The affine chart inclusion over the field or parameter ring of definition. -/
def kummerOpenXSchFT_incl {a : K} (ha : IsUnit (a - 1)) :
    kummerOpenXSchFT ha ⟶ kummerSurfaceSchFT ha :=
  ⟨kummerOpenX_incl a, rfl⟩

instance {a : K} (ha : IsUnit (a - 1)) : IsOpenImmersion (kummerOpenXSchFT_incl ha).hom :=
  inferInstanceAs (IsOpenImmersion (kummerOpenX_incl a))

end Bertrand325
