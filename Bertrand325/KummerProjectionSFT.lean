module

public import Bertrand325.KummerAffineScheme
public import Bertrand325.KummerMarkedAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm

public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory LaurentPolynomial

variable {K : Type*} [CommRing K]

/-- Projection of the smooth affine suspension to the original punctured
line, as a map of separated finite-type schemes over \(K\). -/
def kummerProjectionSchFT {a : K} (ha : IsUnit (a - 1)) :
    kummerSurfaceSchFT ha ⟶ Gm K where
  hom := Sp.map (eval₂ (algebraMap K (KummerSuspensionRing a)) (kummerBaseUnit a))
  over := by
    change Sp.map (eval₂ (algebraMap K (KummerSuspensionRing a)) (kummerBaseUnit a)) ≫
      Sp.map (C (R := K)) = Sp.map (algebraMap K (KummerSuspensionRing a))
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext (fun r => eval₂_C _ _ r))

private def kummerMarkedSchemeMap (a : K) : Sp (KummerMarkedRing a) ⟶ (Gm K).X :=
  Sp.map (kummerMark a).toRingHom

private instance (a : K) : IsClosedImmersion (kummerMarkedSchemeMap a) :=
  IsClosedImmersion.spec_of_surjective _ (kummerMark_surjective a)

/-- The actual scheme of marked endpoints in the separated finite-type
category over the base ring. -/
def kummerMarkedSchFT (a : K) : SchFT K where
  X := Sp (KummerMarkedRing a)
  π := kummerMarkedSchemeMap a ≫ (Gm K).π
  sft := {}

/-- Closed immersion of the marked endpoints into the punctured line over the base. -/
def kummerMarkedSchFT_incl (a : K) : kummerMarkedSchFT a ⟶ Gm K :=
  ⟨kummerMarkedSchemeMap a, rfl⟩

instance (a : K) : IsClosedImmersion (kummerMarkedSchFT_incl a).hom :=
  inferInstanceAs (IsClosedImmersion (kummerMarkedSchemeMap a))

end Bertrand325
