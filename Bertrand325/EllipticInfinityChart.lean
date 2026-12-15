module

public import Bertrand325.EtalePolynomialLocalization
public import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial

variable {R : Type*} [CommRing R]

/-- In the projective chart (Y=1), (x=X/Y) and (z=Z/Y). The homogeneous
Weierstrass equation becomes (z(1-a x z-bz^2)-x^3=0). -/
def ellipticInfinityFactor (a b : R) : (R[X])[X] :=
  1 - C (C a * X) * X - C (C b) * X ^ 2

def ellipticInfinityEquation (a b : R) : (R[X])[X] :=
  X * ellipticInfinityFactor a b - C (X ^ 3)

/-- The neighborhood of infinity where the (z)-derivative and
the factor relating (z) to (x^3) are both units. -/
abbrev EllipticInfinityRing (a b : R) :=
  PolynomialJacobianChart (ellipticInfinityEquation a b) (ellipticInfinityFactor a b)

def ellipticInfinityX (a b : R) : EllipticInfinityRing a b := algebraMap (R[X]) _ X

def ellipticInfinityZ (a b : R) : EllipticInfinityRing a b :=
  polynomialJacobianRoot (ellipticInfinityEquation a b) (ellipticInfinityFactor a b)

theorem ellipticInfinity_etale (a b : R) : Algebra.Etale (R[X]) (EllipticInfinityRing a b) :=
  polynomialJacobianChart_etale _ _

theorem ellipticInfinity_smooth (a b : R) : Algebra.Smooth R (EllipticInfinityRing a b) := by
  letI : Algebra.Etale (R[X]) (EllipticInfinityRing a b) := ellipticInfinity_etale a b
  letI : Algebra.Smooth R (R[X]) :=
    ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp R (R[X]) (EllipticInfinityRing a b)

/-- At infinity the projective boundary has support cut out by the single
coordinate (x). The opens obtained by inverting (x) and (z) coincide. -/
theorem ellipticInfinity_boundary_radical (a b : R) :
    (Ideal.span {ellipticInfinityZ a b}).radical =
      (Ideal.span {ellipticInfinityX a b}).radical := by
  let x := ellipticInfinityX a b
  let z := ellipticInfinityZ a b
  let g := aeval z (ellipticInfinityFactor a b)
  have hu : IsUnit g := by
    have hu : IsUnit (aeval z (ellipticInfinityFactor a b *
        (ellipticInfinityEquation a b).derivative)) := polynomialJacobianRoot_unit _ _
    have he : aeval z (ellipticInfinityFactor a b * (ellipticInfinityEquation a b).derivative) =
        g * aeval z (ellipticInfinityEquation a b).derivative := map_mul (aeval z) _ _
    have hmul := (congrArg (IsUnit : EllipticInfinityRing a b → Prop) he).mp hu
    exact ((Commute.all _ _).isUnit_mul_iff.mp hmul).1
  have h : z * g = x ^ 3 := by
    have hz : aeval z (X * ellipticInfinityFactor a b - C (X ^ 3)) = 0 :=
      polynomialJacobianRoot_relation (ellipticInfinityEquation a b) (ellipticInfinityFactor a b)
    have he : aeval z (X * ellipticInfinityFactor a b - C (X ^ 3)) = z * g - x ^ 3 := by
      simp only [map_sub, map_mul, aeval_X, aeval_C, map_pow, g, x, ellipticInfinityX]
    exact sub_eq_zero.mp (he.symm.trans hz)
  change (Ideal.span {z}).radical = (Ideal.span {x}).radical
  apply le_antisymm
  · apply Ideal.radical_le_radical_iff.mpr
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have hx : x ^ 3 ∈ Ideal.span {x} :=
      (Ideal.span {x}).pow_mem_of_mem (Ideal.subset_span (Set.mem_singleton _)) 3 (by decide)
    have hg : (↑hu.unit⁻¹ : EllipticInfinityRing a b) * g = 1 :=
      (congrArg (fun x : EllipticInfinityRing a b => (↑hu.unit⁻¹ : EllipticInfinityRing a b) * x)
        hu.unit_spec).symm.trans hu.unit.inv_mul
    have hz : z = (↑hu.unit⁻¹ : EllipticInfinityRing a b) * x ^ 3 := by
      calc
        z = (↑hu.unit⁻¹ * g) * z := by rw [hg, one_mul]
        _ = ↑hu.unit⁻¹ * x ^ 3 := by rw [← h]; ring
    rw [hz]
    exact (Ideal.radical (Ideal.span {x})).mul_mem_left _ (Ideal.le_radical hx)
  · apply Ideal.radical_le_radical_iff.mpr
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact ⟨3, h ▸ (Ideal.span {z}).mul_mem_right g (Ideal.subset_span (Set.mem_singleton _))⟩

end Bertrand325
