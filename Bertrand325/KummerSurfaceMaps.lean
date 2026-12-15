module

public import Bertrand325.KummerAffineChartRing
public import Bertrand325.KummerAffineScheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

public noncomputable section

namespace Bertrand325
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial
open scoped TensorProduct

universe u

variable {K : Type u} [CommRing K]

/-- The punctured affine line as a Laurent-spectrum scheme. -/
abbrev kummerPuncturedLine (K : Type*) [CommRing K] : Scheme := Spec (.of (LaurentPolynomial K))

/-- Structural map of the punctured line. -/
def kummerPuncturedLineBase (K : Type*) [CommRing K] :
    kummerPuncturedLine K ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K)))

/-- The product of the two punctured lines over the coefficient scheme. -/
abbrev KummerTorus (K : Type*) [CommRing K] :=
  pullback (kummerPuncturedLineBase K) (kummerPuncturedLineBase K)

private def kummerSpectrumIso {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Spec (.of S) ≅ Spec (.of R) :=
  Scheme.Spec.mapIso e.toCommRingCatIso.op

/-- The fiber-product algebra of two punctured lines is the doubly Laurent
coordinate algebra. -/
def kummerTorusTensorEquiv (K : Type*) [CommRing K] :
    LaurentPolynomial K ⊗[K] LaurentPolynomial K ≃ₐ[K] KummerTorusRing K :=
  (AddMonoidAlgebra.scalarTensorEquiv (M := ℤ) K (LaurentPolynomial K)).restrictScalars K

/-- Scheme-level identification of the principal open with the product of
punctured lines. -/
def kummerOpenXTorusIso (a : K) : KummerTorus K ≅ kummerOpenX a :=
  pullbackSpecIso K (LaurentPolynomial K) (LaurentPolynomial K) ≪≫
    (kummerSpectrumIso (kummerTorusTensorEquiv K).toRingEquiv).symm ≪≫
    kummerSpectrumIso (kummerXChartEquivTorus a).toRingEquiv

/-- The torus chart maps into the actual suspension as an open immersion. -/
@[expose] def kummerTorusIncl (a : K) : KummerTorus K ⟶ kummerSurface a :=
  (kummerOpenXTorusIso a).hom ≫ kummerOpenX_incl a

instance (a : K) : IsOpenImmersion (kummerTorusIncl a) := by
  unfold kummerTorusIncl
  infer_instance

/-- Projection onto the original punctured line, defined by the (z) unit. -/
@[expose] def kummerSurfaceProjection (a : K) : kummerSurface a ⟶ kummerPuncturedLine K :=
  Spec.map (CommRingCat.ofHom (eval₂ (algebraMap K (KummerSuspensionRing a)) (kummerBaseUnit a)))

/-- On the complement of the torus chart, the (z) coordinate is one of the
specified endpoints as a point of the prime spectrum. -/
theorem kummerSurface_closedPart (a : K) (x : PrimeSpectrum (KummerSuspensionRing a))
    (h : kummerCoordinate a 0 ∈ x.asIdeal) :
    kummerCoordinate a 2 - 1 ∈ x.asIdeal ∨
      kummerCoordinate a 2 - algebraMap K _ a ∈ x.asIdeal := by
  apply x.isPrime.mem_or_mem
  rw [← kummerCoordinate_xy]
  exact x.asIdeal.mul_mem_right _ h

end Bertrand325
