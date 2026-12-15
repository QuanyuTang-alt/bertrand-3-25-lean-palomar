module

public import Bertrand325.ComparisonPrecision

@[expose] public noncomputable section

namespace Bertrand325

open Filter MvPolynomial

local notation "ℚbar" => algebraicClosure ℚ ℂ

private def supportRenameEquiv {ι κ K : Type} [CommSemiring K]
    (f : ι → κ) (hf : Function.Injective f) (P : MvPolynomial ι K) :
    P.support ≃ (rename f P).support := by
  classical
  let forward : P.support → (rename f P).support := fun m =>
    ⟨Finsupp.mapDomain f m.1, by
      rw [support_rename_of_injective hf]
      exact Finset.mem_image_of_mem _ m.2⟩
  apply Equiv.ofBijective forward
  constructor
  · intro a b h
    apply Subtype.ext
    exact Finsupp.mapDomain_injective hf (congrArg Subtype.val h)
  · intro b
    have hmem : b.1 ∈ Finset.image (Finsupp.mapDomain f) P.support :=
      support_rename_of_injective (p := P) hf ▸ b.2
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hmem
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩

/-- Injective renaming preserves the affine coefficient height, because it
permutes the nonzero coefficient entries and keeps the added unit. -/
theorem affineCoefficientHeight_rename {ι κ K : Type} [Field K] [NumberField K]
    (f : ι → κ) (hf : Function.Injective f) (P : MvPolynomial ι K) :
    affineCoefficientHeight (rename f P) = affineCoefficientHeight P := by
  let e := supportRenameEquiv f hf P
  let u : Option P.support → K := fun i => i.elim 1 (fun m => P.coeff m.1)
  let v : Option (rename f P).support → K := fun i => i.elim 1 (fun m => (rename f P).coeff m.1)
  have h : v ∘ (Equiv.optionCongr e) = u := by
    funext i
    cases i with
    | none => rfl
    | some m =>
      change (rename f P).coeff (Finsupp.mapDomain f m.1) = P.coeff m.1
      exact coeff_rename_mapDomain f hf P m.1
  have he := Height.logHeight_comp_equiv (Equiv.optionCongr e) v
  rw [h] at he
  unfold affineCoefficientHeight
  change Height.logHeight v / (Module.finrank ℚ K : ℝ) =
    Height.logHeight u / (Module.finrank ℚ K : ℝ)
  rw [he]

namespace ComparisonPolynomialModel

/-- An injective change of variables keeps the same coefficient field. -/
def rename {ι κ : Type} {P : MvPolynomial ι ℚbar}
    (M : ComparisonPolynomialModel P) (f : ι → κ) :
    ComparisonPolynomialModel (MvPolynomial.rename f P) :=
  ⟨M.field, M.finite, MvPolynomial.rename f M.polynomial,
    (map_rename _ _ _).trans (congrArg (MvPolynomial.rename f) M.map_eq)⟩

theorem complexity_rename_le {ι κ : Type} {P : MvPolynomial ι ℚbar}
    (M : ComparisonPolynomialModel P) {f : ι → κ} (hf : Function.Injective f) :
    (M.rename f).complexity ≤ M.complexity := by
  letI : FiniteDimensional ℚ M.field := M.finite
  letI : NumberField M.field := {}
  change max ((MvPolynomial.rename f M.polynomial).totalDegree : ℝ)
      (max (Module.finrank ℚ M.field : ℝ) (affineCoefficientHeight (MvPolynomial.rename f M.polynomial))) ≤
    max (M.polynomial.totalDegree : ℝ)
      (max (Module.finrank ℚ M.field : ℝ) (affineCoefficientHeight M.polynomial))
  rw [affineCoefficientHeight_rename f hf]
  exact max_le_max (by exact_mod_cast totalDegree_rename_le f M.polynomial) le_rfl

end ComparisonPolynomialModel

/-- Low polynomial bounds survive an injective renaming of variables. -/
theorem comparisonLowPolynomial_rename {ι κ J : Type} {l : Filter J} {u : J → ℝ}
    {f : ι → κ} (hf : Function.Injective f) {P : J → MvPolynomial ι ℚbar}
    (h : comparisonLowPolynomial l u P) :
    comparisonLowPolynomial l u (fun j => MvPolynomial.rename f (P j)) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨fun j => (M j).rename f, fun ε hε =>
    (hM ε hε).mono fun j hj => ((M j).complexity_rename_le hf).trans hj⟩

/-- Every subtuple of a representative with gap has gap, in particular the
base coordinates of a point on the comparison graph. -/
theorem comparisonHasGap_project {ι κ J : Type} {l : Filter J} {u : J → ℝ}
    {f : ι → κ} (hf : Function.Injective f) {p : J → κ → ℂ} (h : comparisonHasGap l u p) :
    comparisonHasGap l u (fun j => p j ∘ f) := by
  intro P hP hneg
  have hval (j : J) : aeval (p j) (MvPolynomial.rename f (P j)) = aeval (p j ∘ f) (P j) :=
    aeval_rename f (p j) (P j)
  have hneg' : negligibleAtOne l u (fun j => ‖aeval (p j) (MvPolynomial.rename f (P j))‖) := by
    simpa only [hval] using hneg
  simpa only [hval] using
    h (fun j => MvPolynomial.rename f (P j)) (comparisonLowPolynomial_rename hf hP) hneg'

end Bertrand325
