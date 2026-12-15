module

public import Bertrand325.AlgebraicExponentials
public import Bertrand325.Classes
public import Bertrand325.JetFieldDimensions
import Mathlib.Tactic.Choose

@[expose] public noncomputable section

open scoped UpperHalfPlane

namespace Bertrand325

/-- A nonzero algebraic nome in the open complex unit disc. -/
def IsAlgebraicArgument (q : ℂ) : Prop :=
  IsAlgebraic ℚ q ∧ q ≠ 0 ∧ ‖q‖ < 1

/-- Exactly one index from each multiplicative dependence class. -/
def IsDependenceRepresentativeSet {n : ℕ} (q : Fin n → ℂ) (I : Finset (Fin n)) : Prop :=
  (∀ i, ∃ h : I, MultiplicativelyDependent (q h) (q i)) ∧
    Pairwise (fun i j : I => ¬ MultiplicativelyDependent (q i) (q j))

/-- The set whose rational span is used to choose the logarithmic basis. -/
def logarithmGenerators {n b : ℕ} (z : Fin n → ℂ) (ell : Fin b → ℂ) : Set ℂ :=
  insert theta (Set.range z ∪ Set.range ell)

/-- The ordinary complex assertion in `thm:main` of the manuscript. -/
def MainStatement : Prop :=
  ∀ {n b r : ℕ}, 0 < n →
    ∀ (q : Fin n → ℂ), (∀ i, IsAlgebraicArgument (q i)) →
    ∀ (I : Finset (Fin n)), IsDependenceRepresentativeSet q I →
    ∀ (z : Fin n → ℂ), (∀ i, Complex.exp (z i) = q i) →
    ∀ (ell : Fin b → ℂ), (∀ a, IsAlgebraic ℚ (Complex.exp (ell a))) →
    ∀ (L : Fin (r + 1) → ℂ), L 0 = theta → LinearIndependent ℚ L →
      Submodule.span ℚ (Set.range L) = Submodule.span ℚ (logarithmGenerators z ell) →
    let A := Set.range (fun im : Fin n × Fin 3 => modularJet (q im.1) im.2)
    let F := IntermediateField.adjoin ComplexAlgebraicNumbers (Set.range L)
    let K := IntermediateField.adjoin ComplexAlgebraicNumbers A
    AlgebraicIndependent ComplexAlgebraicNumbers
        (Sum.elim L (fun hm : I × Fin 3 => modularJet (q hm.1) hm.2)) ∧
      Algebra.trdeg ComplexAlgebraicNumbers K = ((3 * I.card : ℕ) : Cardinal) ∧
      Algebra.trdeg ComplexAlgebraicNumbers (F ⊔ K : IntermediateField ComplexAlgebraicNumbers ℂ) =
        ((1 + r + 3 * I.card : ℕ) : Cardinal) ∧
      Algebra.trdeg F (IntermediateField.extendScalars (show F ≤ F ⊔ K from le_sup_left)) =
        ((3 * I.card : ℕ) : Cardinal)

/-- The representative jet independence that the comparison argument must
establish. This proposition is used only to state the downstream reduction. -/
def RepresentativeJetIndependence : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] {r : ℕ} (τ : ι → ℍ) (L : Fin (r + 1) → ℂ),
    (∀ i, IsAlgebraic ℚ (nome (τ i))) →
    Pairwise (fun i j => ¬ MultiplicativelyDependent (nome (τ i)) (nome (τ j))) →
    L 0 = theta → LinearIndependent ℚ L →
    (∀ a, IsAlgebraic ℚ (Complex.exp (L a))) →
    (∀ i, theta * (τ i : ℂ) ∈ Submodule.span ℚ (Set.range L)) →
    AlgebraicIndependent ComplexAlgebraicNumbers
      (Sum.elim L (fun im : ι × Fin 3 => modularJet (nome (τ im.1)) im.2))

/-- Every chosen logarithm of a nome defines an upper-half-plane lift. -/
theorem exists_lift_of_log {q z : ℂ} (h : Complex.exp z = q) (hq : ‖q‖ < 1) :
    ∃ τ : ℍ, theta * (τ : ℂ) = z ∧ nome τ = q := by
  let t := z / theta
  have ht : theta * t = z := by
    dsimp only [t]
    rw [mul_comm, div_mul_cancel₀ _ theta_ne_zero]
  have hz : z.re < 0 := by
    rw [← h, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp] at hq
    exact hq
  have hpos : 0 < t.im := by
    have he : (theta * t).re = -(2 * Real.pi * t.im) := by
      simp [theta, Complex.mul_re, Complex.mul_im]
    rw [← ht, he] at hz
    have hprod : 0 < (2 * Real.pi) * t.im := by simpa only [neg_neg] using neg_pos.mpr hz
    exact pos_of_mul_pos_right hprod (mul_pos zero_lt_two Real.pi_pos).le
  exact ⟨⟨t, hpos⟩, ht, by simpa only [nome, ht] using h⟩

/-- A homogeneous set-membership condition for the original log list gives
algebraic exponentials of every vector in its rational span. -/
theorem algebraic_exp_of_mem_logarithm_span {n b : ℕ} {z : Fin n → ℂ} {ell : Fin b → ℂ}
    (hz : ∀ i, IsAlgebraic ℚ (Complex.exp (z i))) (hell : ∀ a, IsAlgebraic ℚ (Complex.exp (ell a)))
    {v : ℂ} (hv : v ∈ Submodule.span ℚ (logarithmGenerators z ell)) :
    IsAlgebraic ℚ (Complex.exp v) := by
  refine algebraic_exp_of_mem_span ?_ hv
  intro w hw
  rcases hw with rfl | (⟨i, rfl⟩ | ⟨a, rfl⟩)
  · rw [theta, Complex.exp_two_pi_mul_I]
    exact isAlgebraic_one
  · exact hz i
  · exact hell a

/-- Obtain the whole main statement once the representative jet independence
has been proved. The transfer and the compositum calculations are internal. -/
theorem main_of_representative_jet_independence
    (hind : RepresentativeJetIndependence) : MainStatement := by
  classical
  intro n b r hn q hq I hI z hz ell hell L hθ hL hspan
  choose τ hτ hnome using fun i => exists_lift_of_log (hz i) (hq i).2.2
  choose rep hrep using hI.1
  letI : Nonempty I := ⟨rep ⟨0, hn⟩⟩
  have hd (i : Fin n) :
      MultiplicativelyDependent (nome (τ (rep i))) (nome (τ i)) := by
    simpa only [hnome] using hrep i
  have ha (a : Fin (r + 1)) : IsAlgebraic ℚ (Complex.exp (L a)) := by
    apply algebraic_exp_of_mem_logarithm_span (z := z)
      (fun i => by rw [hz i]; exact (hq i).1) hell
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self a)
  have hτspan (i : I) : theta * (τ i : ℂ) ∈ Submodule.span ℚ (Set.range L) := by
    rw [hτ, hspan]
    exact Submodule.subset_span (Or.inr (Or.inl (Set.mem_range_self (i : Fin n))))
  have hs := hind (fun i : I => τ i) L
    (fun i => by simpa only [hnome] using (hq i).1)
    (fun i j hij => by simpa only [hnome] using hI.2 hij)
    hθ hL ha hτspan
  have hqeq : q = fun i => nome (τ i) := funext fun i => (hnome i).symm
  subst q
  refine ⟨hs, ?_⟩
  have dims := jet_field_dimensions_of_joint_independence L τ (fun i : I => (i : Fin n)) rep hd hs
  dsimp only at dims
  simp only [Fintype.card_coe, Nat.add_comm r 1] at dims
  refine ⟨dims.1, dims.2.1, ?_⟩
  let A := Set.range (fun im : Fin n × Fin 3 => modularJet (nome (τ im.1)) im.2)
  let F := IntermediateField.adjoin ComplexAlgebraicNumbers (Set.range L)
  let K := IntermediateField.adjoin ComplexAlgebraicNumbers A
  have he : IntermediateField.extendScalars (show F ≤ F ⊔ K from le_sup_left) =
      IntermediateField.adjoin F A :=
    IntermediateField.restrictScalars_injective ComplexAlgebraicNumbers
      (by rw [IntermediateField.extendScalars_restrictScalars,
        IntermediateField.restrictScalars_adjoin_eq_sup])
  change Algebra.trdeg F (IntermediateField.extendScalars (show F ≤ F ⊔ K from le_sup_left)) = _
  exact he.symm ▸ dims.2.2

end Bertrand325
