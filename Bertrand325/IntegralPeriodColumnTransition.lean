module

public import Bertrand325.IntegralBasisTransition
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Fibers

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

variable {A : Type} [CommRing A] {X : Cell (SchFT A)} {s : (Sp A).pt ℂ} {i : ℤ}
variable [Cell.HBFinite] {n : Type} [Fintype n] [DecidableEq n]

private theorem castBasis_cohomology_coordinates (b : Basis n ℚ (X.HB s ℚ i)) (a : n → ℂ) :
    (X.castBasis s i ℚ ℂ b).equivFun (betti b a) = a := by
  funext j
  simp only [Basis.equivFun_apply, betti, Fintype.linearCombination_apply,
    ← X.castBasis_apply s i ℚ ℂ b, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The coordinate matrices of the same de Rham frame in two integral
Betti bases are related by one integral invertible matrix. -/
theorem integralPeriodColumnTransition_withCoordinates
    (b c : Basis n ℚ (X.HB s ℚ i)) (d : n → X.HN i)
    (P Q : GL n ℂ)
    (hInt : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range c))
    (hP : FitsPeriod s b d P) (hQ : FitsPeriod s c d Q)
    {k : Type} [Field k] (σ : k →+* ℂ) {f : A →+* k}
    {Y : Cell (SchFT k)} {u : Cell.Along Y X (Sp.map f)}
    (e : (Sp.map f).pt (Sp.pt σ) = s) (hu : u.IsCart) :
    ∃ G : GL n ℤ, G.val.map (algebraMap ℤ ℚ) = b.toMatrix c ∧
      ∀ j, G.val.map (algebraMap ℤ ℂ) *ᵥ Q.val.col j = P.val.col j := by
  obtain ⟨G,hG⟩ := complexBasisTransition_of_integral_span_eq b c
    (X.castBasis s i ℚ ℂ b) (X.castBasis s i ℚ ℂ c) (X.castB s i ℚ ℂ)
    (X.castBasis_apply s i ℚ ℂ b) (X.castBasis_apply s i ℚ ℂ c) hInt
  have hRat : G.val.map (algebraMap ℤ ℚ) = b.toMatrix c := by
    ext k j
    have hCol : (X.castBasis s i ℚ ℂ c).equivFun (X.castB s i ℚ ℂ (c j)) = Pi.single j 1 := by
      rw [← X.castBasis_apply s i ℚ ℂ c j]
      funext l
      simp [Basis.equivFun_self,Pi.single_apply,eq_comm]
    have h := hG (X.castB s i ℚ ℂ (c j))
    rw [hCol,Matrix.mulVec_single_one] at h
    have h₀ := congrFun h k
    rw [Basis.equivFun_apply, X.castBasis_repr] at h₀
    change (G.val k j : ℂ) = (b.repr (c j) k : ℂ) at h₀
    change (G.val k j : ℚ) = b.repr (c j) k
    exact_mod_cast h₀
  refine ⟨G,hRat,fun j => ?_⟩
  have heq : betti c (Q.val.col j) = betti b (P.val.col j) :=
    (hu.bijective_pullB ℂ i e).injective ((hQ σ u e hu j).trans (hP σ u e hu j).symm)
  specialize hG (betti c (Q.val.col j))
  rwa [castBasis_cohomology_coordinates c, heq, castBasis_cohomology_coordinates b] at hG

theorem integralPeriodColumnTransition
    (b c : Basis n ℚ (X.HB s ℚ i)) (d : n → X.HN i)
    (P Q : GL n ℂ)
    (hInt : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range c))
    (hP : FitsPeriod s b d P) (hQ : FitsPeriod s c d Q)
    {k : Type} [Field k] (σ : k →+* ℂ) {f : A →+* k}
    {Y : Cell (SchFT k)} {u : Cell.Along Y X (Sp.map f)}
    (e : (Sp.map f).pt (Sp.pt σ) = s) (hu : u.IsCart) :
    ∃ G : GL n ℤ, ∀ j,
      G.val.map (algebraMap ℤ ℂ) *ᵥ Q.val.col j = P.val.col j := by
  obtain ⟨G,_,hG⟩ := integralPeriodColumnTransition_withCoordinates b c d P Q hInt hP hQ σ e hu
  exact ⟨G,hG⟩

end Bertrand325
