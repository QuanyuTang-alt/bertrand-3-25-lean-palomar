module

public import Bertrand325.LevelComparisonBound

@[expose] public noncomputable section

namespace Bertrand325

open Matrix Set MvPolynomial
open scoped UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds MarkedSystems

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ellipticKummerBlockHom_dual {n : ℕ}
    (E : Fin n → GL (Fin 2) ℂ) (K : GL (Option ι) ℂ) :
    ellipticKummerBlockHom n (fun i => glDual (E i), glDual K) =
      glDual (ellipticKummerBlockHom n (E, K)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change glSum (glDual (E 0),
      ellipticKummerBlockHom n ((fun i => glDual (E i.succ)), glDual K)) =
      glDual (glSum (E 0, ellipticKummerBlockHom n (E ∘ Fin.succ, K)))
    rw [ih (fun i => E i.succ), glDual_glSum]
    rfl

theorem ellipticKummerComputedSys_block_matrix {n : ℕ} (τ : Fin n → ℍ) (L : ι → ℂ) :
    (ellipticKummerComputedSys τ L).P =
      ellipticKummerBlockHom n (fun i => ellipticComparisonGL (τ i), kummerComputedComparison L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change glSum (ellipticComparisonGL (τ 0), (ellipticKummerComputedSys (τ ∘ Fin.succ) L).P) = _
    rw [ih]
    rfl

theorem movingEllipticComparisonExtension_at_one (τ : ℍ) :
    movingEllipticComparisonExtension (1, (τ : ℂ)) = ellipticComparisonGL τ := by
  have hp : (1, (τ : ℂ)) ∈ markedPeriodDomain := ⟨one_ne_zero, τ.im_pos⟩
  rw [movingEllipticComparisonExtension, dif_pos hp, UpperHalfPlane.ofComplex_apply]
  rw [movingEllipticComparisonGL, show ellipticComparisonScale 1 hp.1 = 1 by
    apply Units.ext
    change diagonal ![(1 : ℂ), (1 : ℂ)⁻¹] = 1
    rw [inv_one, diagonal_eq_one]
    funext i
    fin_cases i <;> rfl, one_mul]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {n : ℕ} {I : E} {hI : I ^ 2 = -1} {τ : Fin n → ℍ}

namespace LevelEllipticCoframeChart

variable (A : LevelEllipticCoframeChart I hI τ) (L : ι → ℂ)

local notation "H" => ellipticLevelHall E I hI τ
local notation "C" => A.comparisonChart L
local notation "χ" => A.center L
local notation "q" => GeometricComparisonChart.framedPoint C χ

theorem center_matrix :
    (C).comparison χ.1 = glSum (glDual (ellipticKummerComputedSys τ L).P,
      (CohomologyFrameData.tate H 1).comparison (H).zero) := by
  rw [A.matrix_frame L χ, matrix, A.center_variables, ellipticKummerComputedSys_block_matrix]
  simp_rw [A.anchor_period, movingEllipticComparisonExtension_at_one, ellipticKummerBlockHom_dual]

/-- The additional ring coordinates from passing to level are algebraic,
and the full comparison matrix adds only coefficients of the period field. -/
theorem center_coordinates_algebraic :
    ∀ j, IsAlgebraic (IntermediateField.adjoin ComplexAlgebraicNumbers
      (Set.range (comparisonCoordinateProjection (A.readout L) q))) (q j) := by
  rw [A.center_readout]
  let v := ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i))
  let F := IntermediateField.adjoin ComplexAlgebraicNumbers (Set.range v)
  have hv (j : EllipticPeriodGraphIndex ι (Fin n)) : v j ∈ F :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
  have hFull := fullNormalizedComparison_entries_mem F.toSubfield τ L hv
  have hmat : ∀ i j, ((C).comparison χ.1).val i j ∈ F := by
    rintro (i | i) (j | j)
    · rw [A.center_matrix]
      exact hFull.2 (.inl j) (.inl i)
    · rw [A.center_matrix]
      exact F.zero_mem
    · rw [A.center_matrix]
      exact F.zero_mem
    · rw [A.center_matrix]
      change ((CohomologyFrameData.tate H 1).comparison (H).zero).val i j ∈ F
      rw [tateOne_comparison_val]
      exact hv (.inl none)
  have hinv := inverseMatrix_entries_mem F.toSubfield ((C).comparison χ.1) hmat
  let f : EllipticLevelBase E (Fin n) →ₐ[E] ℂ := Sol.equivAlgHom (H).a
  have hread (i : Fin n) (j : Fin 3) :
      f (levelWeierstrassGraphCoordinate E I hI (.inr (i, j))) =
        v (ellipticGraphBaseIndex (ι := ι) (i, j)) := by
    have hb := (C).base_eq χ (.inr (i, j))
    rw [A.center_mark L, Hall.loc_zero] at hb
    have he := congrFun (A.center_readout L) (ellipticGraphBaseIndex (ι := ι) (i, j))
    have hidx : A.readout L (ellipticGraphBaseIndex (ι := ι) (i, j)) = .inl (.inr (i, j)) := by
      fin_cases j <;> rfl
    exact hb.trans (by simpa only [comparisonCoordinateProjection, Function.comp_apply, hidx,
      GeometricComparisonChart.framedPoint, Sum.elim_inl] using he)
  have hn4 : (-4 : ℂ) ∈ F := by
    simpa only [map_neg, map_ofNat] using F.algebraMap_mem (-4 : ComplexAlgebraicNumbers)
  have hGraph (i : Fin n) (j : Fin 3) :
      f (levelWeierstrassGraphCoordinate E I hI (.inr (i, j))) ∈ F := by
    rw [hread i j]
    exact hv (ellipticGraphBaseIndex (i, j))
  have coefficient_mem (c : EllipticLevelBase E (Fin n)) (hc : f (-4 * c) ∈ F) : f c ∈ F := by
    rw [map_mul, map_neg, map_ofNat] at hc
    have he : (-4 : ℂ)⁻¹ * (-4 * f c) = f c := by field_simp
    exact he ▸ F.mul_mem (F.inv_mem hn4) hc
  have hf (i : Fin n) (j : Fin 2) : f (ellipticLevelCoefficient I i j) ∈ F := by
    fin_cases j
    · exact coefficient_mem _ (hGraph i 0)
    · exact coefficient_mem _ (hGraph i 1)
  have halg (j : Option (Fin n × Fin 2)) := levelPolynomialOpen_values_isAlgebraic I hI f
    (F.restrictScalars ℚ) hf j
  rintro (j | (⟨i, j⟩ | ⟨i, j⟩))
  · have he := (C).base_eq χ j
    rw [A.center_mark L, Hall.loc_zero] at he
    change IsAlgebraic F (χ.1 j)
    rw [← he]
    rcases j with j | ⟨i, j⟩
    · exact halg j
    · change IsAlgebraic F (f (levelWeierstrassGraphCoordinate E I hI (.inr (i, j))))
      exact isAlgebraic_algebraMap (⟨_, hGraph i j⟩ : F)
  · exact isAlgebraic_algebraMap (⟨_, hmat i j⟩ : F)
  · exact isAlgebraic_algebraMap (⟨_, hinv i j⟩ : F)

end LevelEllipticCoframeChart
end Bertrand325
