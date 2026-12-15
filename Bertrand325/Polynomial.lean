module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial

/-- Rational bivariate polynomials, as polynomials in Y with coefficients in ℚ[X]. -/
abbrev QXY := Polynomial (Polynomial ℚ)

/-- First evaluate X, then evaluate Y. -/
def evalXY (x y : ℂ) (p : QXY) : ℂ := p.eval₂ (Polynomial.aeval x).toRingHom y

private abbrev F := RatFunc ℚ

private noncomputable def specialize {x : ℂ} (hx : Transcendental ℚ x) : F →+* ℂ :=
  RatFunc.liftRingHom (aeval x).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp hx))

private theorem evalXY_eq_eval₂_map {x : ℂ} (hx : Transcendental ℚ x) (y : ℂ) (p : QXY) :
    evalXY x y p = (p.map (algebraMap (Polynomial ℚ) F)).eval₂ (specialize hx) y := by
  rw [evalXY, eval₂_map]
  congr 1
  exact (RatFunc.liftRingHom_comp_algebraMap _ _).symm

private theorem pos_natDegree_of_vanish {x y : ℂ} (hx : Transcendental ℚ x)
    {p : QXY} (hp : p ≠ 0) (hev : evalXY x y p = 0) : 0 < p.natDegree := by
  by_contra! h
  have hC := eq_C_of_natDegree_le_zero h
  rw [hC] at hev
  have hz : Polynomial.aeval x (p.coeff 0) = 0 := by simpa [evalXY] using hev
  have hc : p.coeff 0 = 0 := (transcendental_iff.mp hx) _ hz
  exact hp (by rw [hC, hc, map_zero])

private theorem isPrimitive_of_vanish {x y : ℂ} (hx : Transcendental ℚ x)
    {p : QXY} (hp : Irreducible p) (hev : evalXY x y p = 0) : p.IsPrimitive :=
  hp.isPrimitive (Nat.ne_of_gt (pos_natDegree_of_vanish hx hp.ne_zero hev))

/-- Two irreducible rational plane polynomials vanishing at a point with
transcendental first coordinate differ by a unit. This is the final
uniqueness argument in Waldschmidt's Problem 3.25. -/
theorem associated_of_common_zero {x y : ℂ} (hx : Transcendental ℚ x)
    {p f : QXY} (hp : Irreducible p) (hf : Irreducible f)
    (hp0 : evalXY x y p = 0) (hf0 : evalXY x y f = 0) : Associated p f := by
  let e := algebraMap (Polynomial ℚ) F
  let : Algebra F ℂ := (specialize hx).toAlgebra
  have pp := isPrimitive_of_vanish hx hp hp0
  have fp := isPrimitive_of_vanish hx hf hf0
  have hp' : Irreducible (p.map e) := pp.irreducible_iff_irreducible_map_fraction_map.mp hp
  have hf' : Irreducible (f.map e) := fp.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hp0' : aeval y (p.map e) = 0 := (evalXY_eq_eval₂_map hx y p).symm.trans hp0
  have hf0' : aeval y (f.map e) = 0 := (evalXY_eq_eval₂_map hx y f).symm.trans hf0
  have hy : IsAlgebraic F y := ⟨p.map e, hp'.ne_zero, hp0'⟩
  have hmin : Irreducible (minpoly F y) := minpoly.irreducible hy.isIntegral
  have hpd := minpoly.dvd (A := F) (x := y) hp0'
  have hfd := minpoly.dvd (A := F) (x := y) hf0'
  have pa : Associated (minpoly F y) (p.map e) :=
    hmin.associated_of_dvd hp' hpd
  have fa : Associated (minpoly F y) (f.map e) :=
    hmin.associated_of_dvd hf' hfd
  have pf := pa.symm.trans fa
  exact associated_of_dvd_dvd
    (pp.dvd_of_fraction_map_dvd_fraction_map pf.dvd)
    (fp.dvd_of_fraction_map_dvd_fraction_map pf.symm.dvd)

/-- The scalar relating two such equations is a nonzero rational number. -/
theorem scalar_of_common_zero {x y : ℂ} (hx : Transcendental ℚ x)
    {p f : QXY} (hp : Irreducible p) (hf : Irreducible f)
    (hp0 : evalXY x y p = 0) (hf0 : evalXY x y f = 0) :
    ∃ c : ℚ, c ≠ 0 ∧ p = C (C c) * f := by
  obtain ⟨u, hu⟩ := (associated_of_common_zero hx hp hf hp0 hf0).symm
  obtain ⟨r, hr, he⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨c, hc, he'⟩ := Polynomial.isUnit_iff.mp hr
  refine ⟨c, hc.ne_zero, ?_⟩
  rw [he', he, mul_comm, hu]

/-- A specialized irreducible equation is simple in the second variable at any
zero with transcendental first coordinate. This is the nonvanishing step in
implicit differentiation of the modular equation. -/
theorem evalXY_derivative_ne_zero {x y : ℂ} (hx : Transcendental ℚ x)
    {p : QXY} (hp : Irreducible p) (hp0 : evalXY x y p = 0) :
    evalXY x y p.derivative ≠ 0 := by
  let e := algebraMap (Polynomial ℚ) F
  have pp := isPrimitive_of_vanish hx hp hp0
  have hp' : Irreducible (p.map e) := pp.irreducible_iff_irreducible_map_fraction_map.mp hp
  have hp0' : (p.map e).eval₂ (specialize hx) y = 0 := (evalXY_eq_eval₂_map hx y p).symm.trans hp0
  rw [evalXY_eq_eval₂_map hx, ← Polynomial.derivative_map]
  exact hp'.separable.eval₂_derivative_ne_zero (specialize hx) hp0'

end Bertrand325
