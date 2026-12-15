module

public import Bertrand325.CosetNormalization
public import Bertrand325.ModularTransfer
public import Bertrand325.FamilyTransfer
public import Theorems.Thm_ModularCurve_exists_phiIrreducible
public import Theorems.Thm_ModularCurve_ModularPolynomialData_eval_E4_cube_div_discriminant_coset_eq_zero
public import Mathlib.Algebra.Polynomial.Eval.Irreducible

@[expose] public noncomputable section

namespace Bertrand325
open scoped UpperHalfPlane IntermediateField
open Polynomial ModularCurve

/-- The genuine integral bivariate modular equation is irreducible, by descent
from the full-level function-field theorem. -/
theorem integral_modular_polynomial_irreducible {N : ℕ} [NeZero N]
    (data : ModularPolynomialData N) (h : PhiIrreducible data) : Irreducible data.Φ := by
  exact Polynomial.Monic.irreducible_of_irreducible_map evalAtJGen data.Φ data.monic h

/-- Every primitive positive triangular rational correspondence satisfies an
actual cyclic modular equation, uniformly in the upper half-plane. -/
theorem modular_polynomial_affine_vanish {N a b d : ℕ} [NeZero N]
    (data : ModularPolynomialData N) (habd : (a,b,d) ∈ primCosetReps N)
    (τ σ : ℍ) (hσ : (σ : ℂ) = ((a : ℂ) * τ + b) / d) :
    (data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ))).eval (j σ) = 0 :=
  data.eval_E4_cube_div_discriminant_coset_eq_zero N habd τ σ hσ

/-- Dependence of actual nomes supplies a positive level and a genuine
irreducible integral modular equation through their modular values. -/
theorem exists_integral_modular_equation_of_dependent {τ σ : ℍ}
    (h : MultiplicativelyDependent (nome τ) (nome σ)) :
    ∃ (N : ℕ) (_ : NeZero N) (data : ModularPolynomialData N),
      PhiIrreducible data ∧ Irreducible data.Φ ∧
      (data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ))).eval (j σ) = 0 := by
  obtain ⟨a,b,d,k,ha,hbd,hg,hrel⟩ := normalized_coset_of_dependent h
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le b) hbd
  letI : NeZero (a*d) := ⟨Nat.mul_ne_zero ha.ne' hd.ne'⟩
  obtain ⟨data, hi⟩ := ModularCurve.exists_phiIrreducible (a*d)
  let σ₀ : ℍ := ⟨(σ : ℂ) - (k : ℂ), by simpa using σ.im_pos⟩
  have h₀ : (σ₀ : ℂ) = ((a : ℂ) * τ + b) / d := by
    change (σ : ℂ) - (k : ℂ) = _
    rw [hrel, add_sub_cancel_right]
  have hj : j σ = j σ₀ := j_eq_of_int_translate k (by
    change (σ : ℂ) = ((σ : ℂ) - (k : ℂ)) + k
    ring)
  refine ⟨a*d, inferInstance, data, hi, integral_modular_polynomial_irreducible data hi, ?_⟩
  rw [hj]
  exact modular_polynomial_affine_vanish data
    ((ModularCurve.mem_primCosetReps (NeZero.ne (a*d))).mpr ⟨rfl,hbd,hg⟩) τ σ₀ h₀

/-- The same genuine integral equation viewed over the rational numbers. -/
def rationalModularPolynomial {N : ℕ} [NeZero N] (data : ModularPolynomialData N) : QXY :=
  data.Φ.map (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- Rational coefficient extension preserves this particular irreducible
monic equation: map it back to the established modular function field. -/
theorem rational_modular_polynomial_irreducible {N : ℕ} [NeZero N]
    (data : ModularPolynomialData N) (h : PhiIrreducible data) :
    Irreducible (rationalModularPolynomial data) := by
  let φ : Polynomial ℚ →+* ℚ⟮ModularCurve.jq⟯ :=
    Polynomial.eval₂RingHom (algebraMap ℚ _) ModularCurve.jGen
  have hφ : φ.comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) = evalAtJGen := by
    ext <;> simp [φ, evalAtJGen]
  have he : (rationalModularPolynomial data).map φ = data.toAdjoin := by
    rw [rationalModularPolynomial, Polynomial.map_map, hφ]
    rfl
  apply Polynomial.Monic.irreducible_of_irreducible_map φ
    (rationalModularPolynomial data) (data.monic.map _)
  rw [he]
  exact h

/-- Rational and integral evaluation of the modular equation agree exactly. -/
theorem evalXY_rational_modular_polynomial {N : ℕ} [NeZero N]
    (data : ModularPolynomialData N) (x y : ℂ) :
    evalXY x y (rationalModularPolynomial data) =
      (data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) x)).eval y := by
  rw [evalXY, rationalModularPolynomial, Polynomial.eval₂_map, Polynomial.eval_map]
  congr 1
  ext <;> simp

/-- Multiplicative dependence gives a positive-slope affine change and a
single genuine modular equation holding identically on that branch. -/
theorem exists_modular_identity_of_dependent {τ σ : ℍ}
    (h : MultiplicativelyDependent (nome τ) (nome σ)) :
    ∃ (r s : ℚ) (hr : 0 < r) (N : ℕ) (_ : NeZero N) (data : ModularPolynomialData N),
      σ = affineUpper r s hr τ ∧ PhiIrreducible data ∧
      ∀ w : ℍ, evalXY (j w) (j (affineUpper r s hr w)) (rationalModularPolynomial data) = 0 := by
  obtain ⟨a,b,d,k,ha,hbd,hg,hrel⟩ := normalized_coset_of_dependent h
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le b) hbd
  have hdQ : 0 < (d : ℚ) := by exact_mod_cast hd
  have hr : 0 < (a : ℚ) / d := div_pos (by exact_mod_cast ha) hdQ
  let r : ℚ := (a : ℚ) / d
  let s₀ : ℚ := (b : ℚ) / d
  let s : ℚ := s₀ + k
  have align (w : ℍ) : (affineUpper r s₀ hr w : ℂ) = ((a : ℂ) * w + b) / d := by
    change (r : ℂ) * (w : ℂ) + (s₀ : ℂ) = _
    simp only [r, s₀, Rat.cast_div, Rat.cast_natCast]
    ring
  have translate (w : ℍ) : (affineUpper r s hr w : ℂ) =
      (affineUpper r s₀ hr w : ℂ) + (k : ℂ) := by
    change (r : ℂ) * (w : ℂ) + (s : ℂ) = (r : ℂ) * (w : ℂ) + (s₀ : ℂ) + k
    simp [s, add_assoc]
  letI : NeZero (a*d) := ⟨Nat.mul_ne_zero ha.ne' hd.ne'⟩
  obtain ⟨data, hi⟩ := ModularCurve.exists_phiIrreducible (a*d)
  have hcoset := (ModularCurve.mem_primCosetReps (NeZero.ne (a*d))).mpr ⟨rfl,hbd,hg⟩
  refine ⟨r,s,hr,a*d,inferInstance,data,?_,hi,?_⟩
  · apply UpperHalfPlane.ext
    rw [translate, align]
    exact hrel
  · intro w
    rw [evalXY_rational_modular_polynomial, j_eq_of_int_translate k (translate w)]
    exact modular_polynomial_affine_vanish data hcoset w _ (align w)

/-- A relation at multiplicatively dependent nomes is the cyclic modular
polynomial up to a nonzero rational scalar, provided the first value is
transcendental. The arithmetic proof of that premise is separate. -/
theorem irreducible_equation_of_dependent {τ σ : ℍ}
    (hdep : MultiplicativelyDependent (nome τ) (nome σ)) (ht : Transcendental ℚ (j τ))
    {P : QXY} (hP : Irreducible P) (hz : evalXY (j τ) (j σ) P = 0) :
    ∃ (N : ℕ) (_ : NeZero N) (data : ModularPolynomialData N) (c : ℚ),
      PhiIrreducible data ∧ c ≠ 0 ∧ P = C (C c) * rationalModularPolynomial data := by
  obtain ⟨N, hN, data, hi, _, h⟩ := exists_integral_modular_equation_of_dependent hdep
  have hm := (evalXY_rational_modular_polynomial data (j τ) (j σ)).trans h
  obtain ⟨c, hc, hscalar⟩ := scalar_of_common_zero ht hP
    (rational_modular_polynomial_irreducible data hi) hz hm
  exact ⟨N, hN, data, c, hi, hc, hscalar⟩

/-- Actual modular equations provide the analytic identities in the finite
family transfer theorem. No identity is an input to this statement. -/
theorem finite_family_transfer_of_dependent {ι : Type} [Finite ι]
    (τ : ι → ℍ) (rep : ι → ι) (K : Subfield ℂ)
    (hrep : ∀ i m, modularJet (nome (τ (rep i))) m ∈ K)
    (ht : ∀ i, Transcendental ℚ (j (τ (rep i))))
    (hdep : ∀ i, MultiplicativelyDependent (nome (τ (rep i))) (nome (τ i))) :
    IntermediateField.adjoin K (Set.range fun im : ι × Fin 3 => modularJet (nome (τ im.1)) im.2) =
      IntermediateField.adjoin K (Set.range fun i => j (τ i)) ∧
    FiniteDimensional K (IntermediateField.adjoin K (Set.range fun i => j (τ i))) := by
  apply finite_family_transfer τ rep K hrep ht
  intro i
  obtain ⟨r,s,hr,N,hN,data,he,hi,h⟩ := exists_modular_identity_of_dependent (hdep i)
  exact ⟨r,s,hr,rationalModularPolynomial data,he,rational_modular_polynomial_irreducible data hi,h⟩

/-- The irreducible monic equation over the formal function field uniquely
specifies the integral polynomial, at every positive level. -/
theorem modular_polynomial_unique {N : ℕ} [NeZero N] {d e : ModularPolynomialData N}
    (hd : PhiIrreducible d) (he : PhiIrreducible e) : d.Φ = e.Φ := by
  have hroot (a : ModularPolynomialData N) : Polynomial.aeval (jqN N) a.toAdjoin = 0 := by
    rw [ModularPolynomialData.toAdjoin, Polynomial.aeval_def, Polynomial.eval₂_map,
      algebraMap_comp_evalAtJGen]
    exact a.eval_eq_zero
  have hi : Function.Injective evalAtJGen := by
    have h : Function.Injective ((algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)) ∘ evalAtJGen) := by
      rw [← RingHom.coe_comp, algebraMap_comp_evalAtJGen]
      exact ModularCurve.PhiGen.evalAtJ_injective
    exact h.of_comp
  apply Polynomial.map_injective evalAtJGen hi
  change d.toAdjoin = e.toAdjoin
  exact (minpoly.eq_of_irreducible_of_monic hd (hroot d) d.toAdjoin_monic).trans
    (minpoly.eq_of_irreducible_of_monic he (hroot e) e.toAdjoin_monic).symm

/-- At positive level the unique irreducible integral modular equation with
monic second variable. At level one this convention gives `Y - X`. -/
def monicCyclicModularData (N : ℕ) [NeZero N] : ModularPolynomialData N :=
  (ModularCurve.exists_phiIrreducible N).choose

theorem monicCyclicModularData_irreducible (N : ℕ) [NeZero N] :
    PhiIrreducible (monicCyclicModularData N) :=
  (ModularCurve.exists_phiIrreducible N).choose_spec

/-- The source uses `X - Y` at level one; retain the monic convention at all
higher levels. -/
def cyclicModularPolynomial (N : ℕ) [NeZero N] : QXY :=
  if N = 1 then -(rationalModularPolynomial (monicCyclicModularData N))
  else rationalModularPolynomial (monicCyclicModularData N)

/-- The level-one convention in the manuscript is exactly `X - Y`. -/
theorem cyclicModularPolynomial_one : cyclicModularPolynomial 1 =
    C (Polynomial.X : Polynomial ℚ) - Polynomial.X := by
  have hi : PhiIrreducible modularPolynomialDataOne := by
    change Irreducible ((Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℤ)).map evalAtJGen)
    simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using
      Polynomial.irreducible_X_sub_C (evalAtJGen Polynomial.X)
  have hg := modular_polynomial_unique (monicCyclicModularData_irreducible 1) hi
  simp [cyclicModularPolynomial, rationalModularPolynomial, hg, modularPolynomialDataOne]

/-- Convert the result for an irreducible equation at dependent arguments to
 the uniquely specified cyclic polynomial, with the manuscript's sign. -/
theorem scalar_cyclic_of_dependent {τ σ : ℍ}
    (hdep : MultiplicativelyDependent (nome τ) (nome σ)) (ht : Transcendental ℚ (j τ))
    {P : QXY} (hP : Irreducible P) (hz : evalXY (j τ) (j σ) P = 0) :
    ∃ (N : ℕ) (_ : NeZero N) (c : ℚ),
      c ≠ 0 ∧ P = C (C c) * cyclicModularPolynomial N := by
  obtain ⟨N, hN, data, c, hi, hc, hp⟩ := irreducible_equation_of_dependent hdep ht hP hz
  have hg := modular_polynomial_unique hi (monicCyclicModularData_irreducible N)
  have hq : rationalModularPolynomial data = rationalModularPolynomial (monicCyclicModularData N) := by
    simp only [rationalModularPolynomial, hg]
  by_cases h : N = 1
  · refine ⟨N, hN, -c, neg_ne_zero.mpr hc, ?_⟩
    rw [hp, hq, cyclicModularPolynomial, ite_eq_left h]
    simp only [map_neg]
    exact (neg_mul_neg (C (C c) : QXY) (rationalModularPolynomial (monicCyclicModularData N))).symm
  · exact ⟨N, hN, c, hc, by rw [hp, hq, cyclicModularPolynomial, ite_eq_right h]⟩

end Bertrand325
