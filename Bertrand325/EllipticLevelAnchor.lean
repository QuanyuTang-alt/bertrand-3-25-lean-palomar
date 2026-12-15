module

public import Bertrand325.EllipticLevelFamily
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Polynomial

/-- The short Weierstrass cubic over an algebraically closed field has
labelled roots with the expected elementary symmetric functions. -/
theorem exists_ellipticLevel_roots {F : Type} [Field F] [IsAlgClosed F] (a b : F) :
    ∃ u v w : F, u + v + w = 0 ∧ a = u * v + u * w + v * w ∧ b = -(u * v * w) := by
  let P : F[X] := X ^ 3 + C a * X + C b
  have hP : P.degree ≠ 0 := by
    have hp : (3 : WithBot ℕ) ≤ P.degree := by
      apply le_degree_of_ne_zero
      simp [P, coeff_mul_X, coeff_X_pow, coeff_C]
    intro e
    rw [e] at hp
    norm_num at hp
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root P hP
  have hu' : u ^ 3 + a * u + b = 0 := by simpa [P, IsRoot] using hu
  let Q : F[X] := X ^ 2 + C u * X + C (u ^ 2 + a)
  have hQ : Q.degree ≠ 0 := by
    have hp : (2 : WithBot ℕ) ≤ Q.degree := by
      apply le_degree_of_ne_zero
      simp only [Q, coeff_add, coeff_X_pow, coeff_mul_X, coeff_C]
      norm_num
    intro e
    rw [e] at hp
    norm_num at hp
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root Q hQ
  have hv' : v ^ 2 + u * v + (u ^ 2 + a) = 0 := by simpa [Q, IsRoot] using hv
  refine ⟨u, v, -u - v, by ring, ?_, ?_⟩
  · linear_combination hv'
  · linear_combination hu' - u * hv'

/-- Every smooth short Weierstrass fiber over an algebraically closed field
admits labelled roots and a square root of each root difference. -/
theorem exists_ellipticLevel_sqrt_labels {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (a b : F) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ u v w x y z : F, u + v + w = 0 ∧ a = u * v + u * w + v * w ∧ b = -(u * v * w) ∧
      x ^ 2 = u - v ∧ y ^ 2 = u - w ∧ z ^ 2 = v - w ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  obtain ⟨u, v, w, h₀, ha, hb⟩ := exists_ellipticLevel_roots a b
  obtain ⟨h₁, h₂, h₃⟩ := ellipticRootDifferences_areUnits h₀ ha hb
    (isUnit_iff_ne_zero.mpr hΔ)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (u - v) (by decide : 0 < 2)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (u - w) (by decide : 0 < 2)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v - w) (by decide : 0 < 2)
  refine ⟨u, v, w, x, y, z, h₀, ha, hb, hx, hy, hz, ?_, ?_, ?_⟩
  · exact fun e => h₁.ne_zero (by simp [← hx, e])
  · exact fun e => h₂.ne_zero (by simp [← hy, e])
  · exact fun e => h₃.ne_zero (by simp [← hz, e])

/-- Complex level coordinates exist over every smooth short cubic.
The reconstructed roots determine its original coefficients. -/
theorem exists_ellipticLevelParameters (I a b : ℂ) (hI : I ^ 2 = -1)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ 1 + t ^ 2 ≠ 0 ∧ 1 - t ^ 2 ≠ 0 ∧
      let x := s * (1 + t ^ 2) / 2
      let y := s * t
      let z := s * (1 - t ^ 2) / (2 * I)
      let w := -(y ^ 2 + z ^ 2) / 3
      let v := w + z ^ 2
      let u := w + y ^ 2
      a = u * v + u * w + v * w ∧ b = -(u * v * w) := by
  obtain ⟨u, v, w, x, y, z, h₀, ha, hb, hx, hy, hz, nx, ny, nz⟩ :=
    exists_ellipticLevel_sqrt_labels a b hΔ
  obtain ⟨hsq, hw, hv, hu⟩ := ellipticLevel_twoTorsion_of_differences u v w x y z h₀ hx hy hz
  obtain ⟨s, t, ns, nt, np, nm, hX, hY, hZ⟩ :=
    ellipticLevel_coordinates_of_roots I x y z hI nx ny nz hsq
  refine ⟨s, t, ns, nt, np, nm, ?_⟩
  dsimp only
  rw [← hY, ← hZ, ← hw, ← hu, ← hv]
  exact ⟨ha, hb⟩

section Evaluation

variable {E κ : Type} [Field E] [CharZero E] [Fintype κ] [Algebra E ℂ]

/-- Reading the two labelled short-cubic coefficients from a complex point
of the affine level chart. -/
theorem ellipticLevelCoefficient_at (I : E) (p : complexPolynomialOpen (ellipticLevelOpenPolynomial E κ))
    (i : κ) :
    let f := affinePolynomialOpenPoint (ellipticLevelOpenPolynomial E κ) p.1 p.2
    let j := algebraMap E ℂ I
    let s := p.1 (i, 0)
    let t := p.1 (i, 1)
    let y := s * t
    let z := s * (1 - t ^ 2) / (2 * j)
    let w := -(y ^ 2 + z ^ 2) / 3
    let v := w + z ^ 2
    let u := w + y ^ 2
    (f (ellipticLevelCoefficient I i 0), f (ellipticLevelCoefficient I i 1)) =
      (u * v + u * w + v * w, -(u * v * w)) := by
  dsimp only
  let f := affinePolynomialOpenPoint (ellipticLevelOpenPolynomial E κ) p.1 p.2
  let e := algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
  let j := algebraMap E ℂ I
  let s := p.1 (i, 0)
  let t := p.1 (i, 1)
  let y := s * t
  let z := s * (1 - t ^ 2) / (2 * j)
  let w := -(y ^ 2 + z ^ 2) / 3
  have hmap (P : MvPolynomial (κ × Fin 2) E) :
      f (e P) = MvPolynomial.aeval p.1 P :=
    affinePolynomialOpenPoint_map (ellipticLevelOpenPolynomial E κ) p.1 p.2 P
  have hy : f (e (ellipticLevelSqrtPolynomial I i 1)) = y := by
    change f (e (MvPolynomial.X (i, 0) * MvPolynomial.X (i, 1))) = _
    rw [hmap, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have hz : f (e (ellipticLevelSqrtPolynomial I i 2)) = z := by
    change f (e (MvPolynomial.C ((2 * I)⁻¹) * MvPolynomial.X (i, 0) *
      (1 - MvPolynomial.X (i, 1) ^ 2))) = _
    simp only [hmap, map_mul, map_sub, map_pow, map_one,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_inv₀, map_ofNat]
    change (2 * j)⁻¹ * s * (1 - t ^ 2) = z
    unfold z
    rw [div_eq_mul_inv]
    ring
  have hw : f (ellipticLevelTwoTorsion I i 2) = w := by
    change f (algebraMap E _ (-(3 : E)⁻¹) *
      ((e (ellipticLevelSqrtPolynomial I i 1)) ^ 2 + (e (ellipticLevelSqrtPolynomial I i 2)) ^ 2)) = _
    simp only [map_mul, f.commutes, map_neg, map_inv₀, map_ofNat, map_add, map_pow, hy, hz]
    unfold w
    rw [div_eq_mul_inv]
    ring
  have hu : f (ellipticLevelTwoTorsion I i 0) = w + y ^ 2 := by
    change f (ellipticLevelTwoTorsion I i 2 + (e (ellipticLevelSqrtPolynomial I i 1)) ^ 2) = _
    rw [map_add, map_pow, hw, hy]
  have hv : f (ellipticLevelTwoTorsion I i 1) = w + z ^ 2 := by
    change f (ellipticLevelTwoTorsion I i 2 + (e (ellipticLevelSqrtPolynomial I i 2)) ^ 2) = _
    rw [map_add, map_pow, hw, hz]
  let U := ellipticLevelTwoTorsion I i 0
  let V := ellipticLevelTwoTorsion I i 1
  let W := ellipticLevelTwoTorsion I i 2
  change (f (U * V + U * W + V * W), f (-(U * V * W))) = _
  simp only [U, V, W, hu, hv, hw, map_add, map_mul, map_neg] <;> rfl

/-- Every tuple of smooth short cubics has a point over it on the affine
level parameter chart. -/
theorem exists_ellipticLevelAnchor (I : E) (hI : I ^ 2 = -1) (a b : κ → ℂ)
    (hΔ : ∀ i, 4 * a i ^ 3 + 27 * b i ^ 2 ≠ 0) :
    ∃ p : complexPolynomialOpen (ellipticLevelOpenPolynomial E κ),
      ∀ i : κ,
        let f := affinePolynomialOpenPoint (ellipticLevelOpenPolynomial E κ) p.1 p.2
        (f (ellipticLevelCoefficient I i 0), f (ellipticLevelCoefficient I i 1)) = (a i, b i) := by
  classical
  let j := algebraMap E ℂ I
  have hj : j ^ 2 = -1 := by
    dsimp [j]
    rw [← map_pow, hI, map_neg, map_one]
  choose s t hs ht hp hm hab using
    fun i => exists_ellipticLevelParameters j (a i) (b i) hj (hΔ i)
  let raw : κ × Fin 2 → ℂ := fun k => (![s k.1, t k.1] : Fin 2 → ℂ) k.2
  have hraw : MvPolynomial.aeval raw (ellipticLevelOpenPolynomial E κ) ≠ 0 := by
    apply ellipticLevelOpenPolynomial_aeval
    intro i
    exact ⟨hs i, ht i, hp i, hm i⟩
  let p : complexPolynomialOpen (ellipticLevelOpenPolynomial E κ) := ⟨raw, hraw⟩
  refine ⟨p, fun i => (ellipticLevelCoefficient_at I p i).trans ?_⟩
  exact Prod.ext (hab i).1.symm (hab i).2.symm

end Evaluation

end Bertrand325
