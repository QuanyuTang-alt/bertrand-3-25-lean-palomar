module

public import Bertrand325.LevelWeierstrassFamily
public import Bertrand325.EllipticLevelReadout
public import Bertrand325.ComparisonPolynomialReadout
public import Bertrand325.PolynomialOpenHall

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {κ : Type} [Fintype κ] (I : E) (hI : I ^ 2 = -1)

theorem levelWeierstrassGraphCoordinate_at_periodPair
    (f : EllipticLevelBase E κ →ₐ[E] ℂ) (P : κ → PeriodPair)
    (h : ∀ i, f (ellipticLevelCoefficient I i 0) = -(P i).g₂ / 4 ∧
      f (ellipticLevelCoefficient I i 1) = -(P i).g₃ / 4) (i : κ) (j : Fin 3) :
    f (levelWeierstrassGraphCoordinate E I hI (.inr (i, j))) =
      ![ellipticPeriodCoordinates (P i) .g₂, ellipticPeriodCoordinates (P i) .g₃,
        ellipticPeriodCoordinates (P i) .discriminantInverse] j := by
  exact congrFun (weierstrassGraphCoordinate_at_lattice _ _
    (ellipticLevelBase_two_isUnit E) (ellipticLevelCoefficient_discriminant_isUnit I hI i)
    f.toRingHom (P i) (h i).1 (h i).2) j

theorem levelGraphCoordinates_coefficients
    {f g : EllipticLevelBase E κ →ₐ[E] ℂ}
    (h : ∀ i (j : Fin 3),
      f (levelWeierstrassGraphCoordinate E I hI (.inr (i, j))) =
      g (levelWeierstrassGraphCoordinate E I hI (.inr (i, j)))) :
    ∀ i, f (ellipticLevelCoefficient I i 0) = g (ellipticLevelCoefficient I i 0) ∧
      f (ellipticLevelCoefficient I i 1) = g (ellipticLevelCoefficient I i 1) := by
  intro i
  have h0 := h i 0
  have h1 := h i 1
  change f (-4 * ellipticLevelCoefficient I i 0) = g (-4 * ellipticLevelCoefficient I i 0) at h0
  change f (-4 * ellipticLevelCoefficient I i 1) = g (-4 * ellipticLevelCoefficient I i 1) at h1
  simp only [map_mul, map_neg, map_ofNat] at h0 h1
  exact ⟨mul_left_cancel₀ (by norm_num : (-4 : ℂ) ≠ 0) h0,
    mul_left_cancel₀ (by norm_num : (-4 : ℂ) ≠ 0) h1⟩

include hI in
/-- All remaining standard affine coordinates of the level open are
algebraic over the field containing the two Weierstrass coefficients. -/
theorem levelPolynomialOpen_values_isAlgebraic
    (f : EllipticLevelBase E κ →ₐ[E] ℂ) (F : IntermediateField ℚ ℂ)
    (h : ∀ i (j : Fin 2), f (ellipticLevelCoefficient I i j) ∈ F) :
    ∀ j, IsAlgebraic F (f (affinePolynomialOpenCoord (ellipticLevelOpenPolynomial E κ) j)) := by
  let d := ellipticLevelOpenPolynomial E κ
  have hAlg (a : E) : IsIntegral F (algebraMap E ℂ a) := by
    have ha : IsIntegral ℚ (algebraMap E ℂ a) :=
      (IsIntegral.of_finite ℚ a).map (IsScalarTower.toAlgHom ℚ E ℂ)
    exact ha.tower_top
  have hz (i : κ) (j : Fin 2) :
      IsAlgebraic F (f (affinePolynomialOpenCoord d (some (i, j)))) :=
    ellipticLevelPoint_parameters_isAlgebraic I hI i f
      ⟨_, h i 0⟩ ⟨_, h i 1⟩ rfl rfl (hAlg I) j
  rintro (_ | ⟨i, j⟩)
  · let x : κ × Fin 2 → ℂ := fun j => f (affinePolynomialOpenCoord d (some j))
    have he : f.comp (IsScalarTower.toAlgHom E (MvPolynomial (κ × Fin 2) E)
        (EllipticLevelBase E κ)) = MvPolynomial.aeval x := by
      apply MvPolynomial.algHom_ext
      intro j
      exact (aeval_X x j).symm
    have hi := congrArg f (IsLocalization.Away.mul_invSelf (S := EllipticLevelBase E κ) d)
    change f (algebraMap _ _ d * affinePolynomialOpenCoord d none) = f 1 at hi
    rw [map_mul, map_one, show f (algebraMap _ _ d) = aeval x d from DFunLike.congr_fun he d] at hi
    rw [eq_inv_of_mul_eq_one_right hi]
    have ha (P : MvPolynomial (κ × Fin 2) E) : IsIntegral F (aeval x P) := by
      induction P using MvPolynomial.induction_on with
      | C a => simpa only [aeval_C] using hAlg a
      | add P Q hP hQ => simpa only [map_add] using hP.add hQ
      | mul_X P i hP => simpa only [map_mul, aeval_X] using hP.mul (hz i.1 i.2).isIntegral
    exact (ha d).inv.isAlgebraic
  · exact hz i j

end Bertrand325
