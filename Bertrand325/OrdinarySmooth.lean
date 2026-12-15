module

public import Bertrand325.ComparisonLocus
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Smooth.Locus

@[expose] public noncomputable section

open MvPolynomial

namespace Bertrand325

section OrdinaryLocus

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

/-- The ordinary Zariski locus of a complex point has this coordinate ring
over its chosen field of definition. -/
abbrev OrdinaryCoordRing (v : ι → K) :=
  MvPolynomial ι k ⧸ relationIdeal (R := k) v

/-- Evaluation at the original point, descending through all and only
the polynomial equations of that point. -/
def ordinaryPointEval (v : ι → K) : OrdinaryCoordRing (k := k) v →ₐ[k] K :=
  Ideal.Quotient.liftₐ _ (aeval v) (fun _ h => h)

@[simp] theorem ordinaryPointEval_mk (v : ι → K) (p : MvPolynomial ι k) :
    ordinaryPointEval (k := k) v (Ideal.Quotient.mk _ p) = aeval v p := rfl

theorem ordinaryPointEval_injective (v : ι → K) :
    Function.Injective (ordinaryPointEval (k := k) v) := by
  intro p q h
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  apply Ideal.Quotient.eq.mpr
  change aeval v (p - q) = 0
  rw [map_sub, sub_eq_zero]
  exact h

instance ordinaryRelations_isPrime (v : ι → K) :
    (relationIdeal (R := k) v).IsPrime :=
  RingHom.ker_isPrime (aeval (R := k) v)

instance ordinaryCoordRing_isDomain (v : ι → K) :
    IsDomain (OrdinaryCoordRing (k := k) v) := inferInstance

/-- The scheme point underneath the field-valued point on its Zariski locus. -/
def ordinaryLocusPoint (v : ι → K) : PrimeSpectrum (OrdinaryCoordRing (k := k) v) :=
  ⟨RingHom.ker (ordinaryPointEval (k := k) v).toRingHom,
    RingHom.ker_isPrime (ordinaryPointEval (k := k) v).toRingHom⟩

/-- The evaluation point is the generic point of its own locus. -/
@[simp] theorem ordinaryLocusPoint_asIdeal (v : ι → K) :
    (ordinaryLocusPoint (k := k) v).asIdeal = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot _).mp (ordinaryPointEval_injective v)

/-- Over a perfect coefficient field the original point lies in the smooth
locus of its own ordinary Zariski locus. -/
theorem ordinaryLocusPoint_mem_smoothLocus [PerfectField k] [Finite ι] (v : ι → K) :
    ordinaryLocusPoint (k := k) v ∈ Algebra.smoothLocus k (OrdinaryCoordRing (k := k) v) := by
  let A := OrdinaryCoordRing (k := k) v
  letI : Algebra.FiniteType k A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hpoint : ordinaryLocusPoint (k := k) v = ⟨(⊥ : Ideal A), Ideal.isPrime_bot⟩ :=
    PrimeSpectrum.ext (ordinaryLocusPoint_asIdeal v)
  rw [hpoint]
  change Algebra.FormallySmooth k (Localization.AtPrime (⊥ : Ideal A))
  haveI : IsFractionRing A (Localization.AtPrime (⊥ : Ideal A)) := by
    simpa only [Ideal.primeCompl_bot] using
      Localization.isLocalization (M := (⊥ : Ideal A).primeCompl)
  letI : Field (Localization.AtPrime (⊥ : Ideal A)) := IsFractionRing.toField A
  exact Algebra.FormallySmooth.of_perfectField

/-- A polynomial nonzero at the actual point cuts out a principal
neighborhood whose ordinary coordinate ring is smooth. -/
theorem exists_smooth_principalOpen_ordinaryLocus [PerfectField k] [Finite ι] (v : ι → K) :
    ∃ p : MvPolynomial ι k, aeval v p ≠ 0 ∧
      Algebra.Smooth k (Localization.Away
        (Ideal.Quotient.mk (relationIdeal (R := k) v) p)) := by
  let A := OrdinaryCoordRing (k := k) v
  letI : Algebra.FiniteType k A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  letI : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let x := ordinaryLocusPoint (k := k) v
  haveI : Algebra.IsSmoothAt k x.asIdeal := ordinaryLocusPoint_mem_smoothLocus v
  obtain ⟨f, hfx, hf⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k x.asIdeal
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  exact ⟨p, hfx, hf⟩

end OrdinaryLocus

end Bertrand325
