module

public import Bertrand325.IntegralPeriodColumnTransition

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Matrix MatrixGroups Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open scoped AlgebraicGeometry Matrix

variable {A : Type} [CommRing A] {s : (Sp A).pt ℂ}
variable {X : Cell (SchFT A)} {i : ℤ} [Cell.HBFinite]
variable {n : Type} [Fintype n] [DecidableEq n]

private theorem fittedGauge_coords (b : Basis n ℚ (X.HB s ℚ i)) (v : n → ℂ) :
    (X.castBasis s i ℚ ℂ b).equivFun (betti b v) = v := by
  ext j
  simp only [Basis.equivFun_apply, betti, Fintype.linearCombination_apply,
    ← X.castBasis_apply s i ℚ ℂ b, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- With two bases of the same integral lattice, the fitted period unit
in one basis provides the fitted period unit in the other basis. -/
theorem fittedGauge_exists (b c : Basis n ℚ (X.HB s ℚ i)) (d : n → X.HN i)
    (Q : GL n ℂ) (hQ : FitsPeriod s c d Q)
    (hInt : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range c)) :
    ∃ G : GL n ℤ, FitsPeriod s b d ((GeneralLinearGroup.map (algebraMap ℤ ℂ) G) * Q) := by
  obtain ⟨G,hG⟩ := complexBasisTransition_of_integral_span_eq b c
    (X.castBasis s i ℚ ℂ b) (X.castBasis s i ℚ ℂ c) (X.castB s i ℚ ℂ)
    (X.castBasis_apply s i ℚ ℂ b) (X.castBasis_apply s i ℚ ℂ c) hInt
  refine ⟨G,?_⟩
  have hβ (v : n → ℂ) : betti b (G.val.map (algebraMap ℤ ℂ) *ᵥ v) = betti c v := by
    apply (X.castBasis s i ℚ ℂ b).equivFun.injective
    rw [fittedGauge_coords]
    have h := hG (betti c v)
    rw [fittedGauge_coords] at h
    exact h
  intro k _ σ t Y u e hu j
  change u.pullB ℂ i e (betti b ((G.val.map (algebraMap ℤ ℂ) * Q.val).col j)) = _
  rw [Matrix.col_mul_eq_mulVec_col,hβ]
  exact hQ σ u e hu j

/-- Fitting to the same two geometric frames determines the period unit. -/
theorem fittedGauge_unique (b : Basis n ℚ (X.HB s ℚ i)) (d : n → X.HN i)
    (P Q : GL n ℂ) (hP : FitsPeriod s b d P) (hQ : FitsPeriod s b d Q) : P = Q := by
  let f := s.toRingHom
  let u := X.bc (Sp.map f)
  have e : (Sp.map f).pt (Sp.pt (RingHom.id ℂ)) = s := by
    rw [Sp.map_pt,Sp.toRingHom_pt,RingHom.id_comp,Sp.pt_toRingHom]
  apply Units.ext
  ext j l
  have h := (hP (RingHom.id ℂ) u e (X.isCart_bc (Sp.map f)) l).trans
    (hQ (RingHom.id ℂ) u e (X.isCart_bc (Sp.map f)) l).symm
  have he := ((X.isCart_bc (Sp.map f)).bijective_pullB ℂ i e).injective h
  have hCol := congrArg (X.castBasis s i ℚ ℂ b).equivFun he
  rw [fittedGauge_coords, fittedGauge_coords] at hCol
  exact congrFun hCol j

end Bertrand325
