module

public import Bertrand325.CoefficientComplexity
public import Bertrand325.ComparisonLocus
public import Bertrand325.ResidueIsolation
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public noncomputable section

namespace Bertrand325

open Filter MvPolynomial
open scoped Topology

local notation "ℚbar" => algebraicClosure ℚ ℂ

/-- A polynomial together with a number field containing its coefficients. The
affine coefficient height is computed in this field with absolute-degree
normalization. -/
structure ComparisonPolynomialModel {ι : Type} (P : MvPolynomial ι ℚbar) where
  field : IntermediateField ℚ ℚbar
  finite : FiniteDimensional ℚ field
  polynomial : MvPolynomial ι field
  map_eq : MvPolynomial.map field.val.toRingHom polynomial = P

namespace ComparisonPolynomialModel

/-- Every fixed algebraic polynomial has a finite coefficient model. -/
theorem exists_model {ι : Type} (P : MvPolynomial ι ℚbar) :
    Nonempty (ComparisonPolynomialModel P) := by
  obtain ⟨E, Q, hfin, hmap, _⟩ := exists_finite_coefficient_model (K := ℚ) P
  exact ⟨⟨E, hfin, Q, hmap⟩⟩

/-- The common bound for degree, coefficient field degree and affine height. -/
def complexity {ι : Type} {P : MvPolynomial ι ℚbar} (M : ComparisonPolynomialModel P) : ℝ :=
  letI : FiniteDimensional ℚ M.field := M.finite
  letI : NumberField M.field := {}
  max (M.polynomial.totalDegree : ℝ)
    (max (Module.finrank ℚ M.field : ℝ) (affineCoefficientHeight M.polynomial))

end ComparisonPolynomialModel

/-- At infinite scale, a real bound is subpower if it is bounded by every
positive standard power of the scale. -/
def comparisonSubpower {J : Type} (l : Filter J) (u b : J → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, b j ≤ u j ^ ε

/-- The low condition for an internal polynomial in setting U. -/
def comparisonLowPolynomial {ι J : Type} (l : Filter J) (u : J → ℝ)
    (P : J → MvPolynomial ι ℚbar) : Prop :=
  ∃ M : ∀ j, ComparisonPolynomialModel (P j),
    comparisonSubpower l u (fun j => (M j).complexity)

/-- A fixed polynomial is low at every infinite scale. -/
theorem comparisonLowPolynomial_const {ι J : Type} {l : Filter J} {u : J → ℝ}
    (hu : Tendsto u l atTop) (P : MvPolynomial ι ℚbar) :
    comparisonLowPolynomial l u (fun _ => P) := by
  obtain ⟨M⟩ := ComparisonPolynomialModel.exists_model P
  refine ⟨fun _ => M, fun ε hε => ?_⟩
  exact (tendsto_atTop.mp ((tendsto_rpow_atTop hε).comp hu)) M.complexity

/-- The norm criterion for moderate tuples at precision one. -/
def comparisonModerate {ι J : Type} [Fintype ι] (l : Filter J) (u : J → ℝ)
    (p : J → (ι → ℂ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, Real.log (max 1 ‖p j‖) ≤ u j ^ (1 + ε)

/-- A fixed finite tuple satisfies the moderate norm criterion. -/
theorem comparisonModerate_const {ι J : Type} [Fintype ι] {l : Filter J} {u : J → ℝ}
    (hu : Tendsto u l atTop) (p : ι → ℂ) :
    comparisonModerate l u (fun _ => p) := by
  intro ε hε
  filter_upwards [fixed_tuple_moderate hu p, (tendsto_atTop.mp hu) 1] with j h hj
  exact h.trans (by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hj (show (1 : ℝ) ≤ 1 + ε by linarith))

/-- Gap at precision one for polynomial sequences satisfying the low
coefficient bounds. -/
def comparisonHasGap {ι J : Type} (l : Filter J) (u : J → ℝ)
    (p : J → (ι → ℂ)) : Prop :=
  ∀ P, comparisonLowPolynomial l u P →
    negligibleAtOne l u (fun j => ‖aeval (p j) (P j)‖) →
      ∀ᶠ j in l, aeval (p j) (P j) = 0

/-- Gap belongs to the residue representative as an actual filter germ. -/
theorem comparisonHasGap_congr {ι J : Type} {l : Filter J} {u : J → ℝ}
    {p q : J → (ι → ℂ)} (heq : p =ᶠ[l] q) (hgap : comparisonHasGap l u q) :
    comparisonHasGap l u p :=
  gap_of_eq_germ (Germ.coe_eq.mpr heq) (comparisonLowPolynomial l u) hgap

/-- If a standard point is isolated by finitely many equations on its graph,
any graph representative with gap in its residue is the original germ. -/
theorem comparisonHasGap_of_isolatedGraph_lift {ι κ J : Type} [Fintype ι]
    {l : Filter J} {u : J → ℝ} (hu : Tendsto u l atTop) {p : ι → ℂ}
    (G : Set (ι → ℂ)) (P : κ → MvPolynomial ι ℚbar) (s : Finset κ)
    (hp : ∀ i ∈ s, aeval p (P i) = 0)
    (hiso : ∀ᶠ x in 𝓝 p, x ∈ G → (∀ i ∈ s, aeval x (P i) = 0) → x = p)
    {q : J → (ι → ℂ)} (hq : negligibleAtOne l u (fun j => dist (q j) p))
    (hG : ∀ᶠ j in l, q j ∈ G) (hgap : comparisonHasGap l u q) :
    comparisonHasGap l u (fun _ => p) := by
  let Q (i : κ) := MvPolynomial.map (algebraMap ℚbar ℂ) (P i)
  have hev (x : ι → ℂ) (i : κ) : eval x (Q i) = aeval x (P i) :=
    (eval₂_eq_eval_map (algebraMap ℚbar ℂ) x (P i)).symm
  have he := germ_eq_of_isolated_polynomial_graph G Q s hu hq hG
    (fun i hi => (hev p i).trans (hp i hi))
    (hiso.mono fun x h hx hQ => h hx fun i hi => (hev x i).symm.trans (hQ i hi))
    (fun i _ hn => by
      simp only [hev] at hn ⊢
      exact hgap (fun _ => P i) (comparisonLowPolynomial_const hu (P i)) hn)
  exact comparisonHasGap_congr (Germ.coe_eq.mp he.symm) hgap

/-- For a fixed representative with gap, every low equation of its residue
comes from the same finite set of ordinary generators of its relation ideal. -/
theorem comparisonLowEquations_of_fixedGap {ι J : Type} [Finite ι]
    {l : Filter J} {u : J → ℝ} (p : ι → ℂ)
    (hgap : comparisonHasGap l u (fun _ => p)) :
    ∃ S : Finset (MvPolynomial ι ℚbar), (∀ f ∈ S, aeval p f = 0) ∧
      ∀ P : J → MvPolynomial ι ℚbar, comparisonLowPolynomial l u P →
        (negligibleAtOne l u (fun j => ‖aeval p (P j)‖) ↔
          ∃ c : J → S → MvPolynomial ι ℚbar,
            ∀ᶠ j in l, ∑ f : S, c j f * f.1 = P j) := by
  obtain ⟨S, hS, hgen⟩ := eventually_generates_relations_at_fixed_point (k := ℚbar) p l
  refine ⟨S, hS, fun P hP => ?_⟩
  rw [← hgen P]
  refine ⟨hgap P hP, fun hzero => ⟨2, by norm_num, hzero.mono ?_⟩⟩
  intro j hj
  simp [hj, (Real.exp_pos _).le]

end Bertrand325
