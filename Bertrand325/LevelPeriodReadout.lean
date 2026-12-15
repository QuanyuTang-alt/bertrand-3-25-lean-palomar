module

public import Bertrand325.LevelEllipticCoframeChart

@[expose] public noncomputable section

namespace Bertrand325
open Matrix MvPolynomial
open scoped UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {n : ℕ} {I : E} {hI : I ^ 2 = -1} {τ : Fin n → ℍ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace LevelEllipticCoframeChart

variable (A : LevelEllipticCoframeChart I hI τ) (L : ι → ℂ)

local notation "K" => ellipticKummerSumIndex ι n
local notation "B" => (Option (Fin n × Fin 2) ⊕ (Fin n × Fin 3))
local notation "C" => A.comparisonChart L

def readout (_ : LevelEllipticCoframeChart I hI τ) (_ : ι → ℂ) : EllipticPeriodGraphIndex ι (Fin n) → FullComparisonIndex B (K ⊕ Unit) :=
  cohomologyPeriodReadout
    (fun i j => .inr (i, j))
    ellipticBlockIndex
    (fun a j => kummerBlockIndex n (if j = 0 then none else some a))

def domainOfFrame (x : (C).domain) : A.domain :=
  ⟨principalComparisonReadVariables x.1, x.2.1⟩

def periodPair (x : (C).domain) (i : Fin n) : PeriodPair :=
  markedPeriodPair ⟨A.periodParameters (A.domainOfFrame L x).1 i,
    A.period_domain (A.domainOfFrame L x) i⟩

theorem matrix_frame (x : (C).domain) :
    (C).comparison x.1 = A.matrix L (A.domainOfFrame L x).1 := rfl

theorem readout_eq (x : (C).domain) :
    comparisonCoordinateProjection (A.readout L) ((C).framedPoint x) =
      ellipticPeriodGraphPoint L (A.periodPair L x) := by
  classical
  let u := A.domainOfFrame L x
  let z := A.periodParameters u.1
  let G : Fin n → GL (Fin 2) ℂ := fun i => movingEllipticComparisonExtension (z i)
  have hG (i : Fin n) :
      (G i).val = !![(A.periodPair L x i).ω₁, (A.periodPair L x i).ω₂;
        weierstrassQuasiPeriod (A.periodPair L x i)
          ⟨(A.periodPair L x i).ω₁, (A.periodPair L x i).ω₁_mem_lattice⟩,
        weierstrassQuasiPeriod (A.periodPair L x i)
          ⟨(A.periodPair L x i).ω₂, (A.periodPair L x i).ω₂_mem_lattice⟩] := by
    rw [show G i = movingEllipticComparisonGL (z i).1 (A.period_domain u i).1
      (UpperHalfPlane.ofComplex (z i).2) by
      have hz : z i ∈ markedPeriodDomain := A.period_domain u i
      change (if hy : z i ∈ markedPeriodDomain then
        movingEllipticComparisonGL (z i).1 hy.1 (UpperHalfPlane.ofComplex (z i).2)
        else 1) = _
      rw [dif_pos hz]]
    exact movingEllipticComparisonGL_entries _ _ _
  apply cohomologyPeriodReadout_eq
  · intro i j
    have he := (C).base_eq x (.inr (i, j))
    change x.1 (.inr (i, j)) = _
    rw [← he]
    have h := levelWeierstrassGraphCoordinate_at_periodPair I hI
      (Sol.equivAlgHom ((ellipticLevelHall E I hI τ).loc (A.mark u))) (A.periodPair L x)
      (A.coefficients u) i j
    change (Sol.equivAlgHom ((ellipticLevelHall E I hI τ).loc (A.mark u)))
      (levelWeierstrassGraphCoordinate E I hI (.inr (i, j))) = _
    fin_cases j <;> exact h
  · exact tateOne_comparison_val (ellipticLevelHall E I hI τ)
      (ellipticLevelHall E I hI τ).zero () ()
  · intro i
    change (((C).comparison x.1)⁻¹).val
      (.inl (kummerBlockIndex n (some i))) (.inl (kummerBlockIndex n none)) = L i
    rw [A.matrix_frame L x, matrix, ← map_inv]
    change ((ellipticKummerBlockHom n _ )⁻¹).val
        (kummerBlockIndex n (some i)) (kummerBlockIndex n none) = _
    rw [← map_inv, ellipticKummerBlockHom_kummer]
    change (kummerComputedComparison L).val none (some i) = _
    rw [kummerComputedComparison, kummerAffine_matrix]
  · intro i
    refine ⟨G i, hG i, ?_, ?_⟩
    · intro j k
      change (((C).comparison x.1)⁻¹).val
        (.inl (ellipticBlockIndex i k)) (.inl (ellipticBlockIndex i j)) = _
      rw [A.matrix_frame L x, matrix, ← map_inv]
      change ((ellipticKummerBlockHom n _)⁻¹).val
        (ellipticBlockIndex i k) (ellipticBlockIndex i j) = _
      rw [← map_inv, ellipticKummerBlockHom_elliptic]
      rfl
    · intro j k
      change ((C).comparison x.1).val
        (.inl (ellipticBlockIndex i k)) (.inl (ellipticBlockIndex i j)) = _
      rw [A.matrix_frame L x, matrix]
      change (ellipticKummerBlockHom n _).val
        (ellipticBlockIndex i k) (ellipticBlockIndex i j) = _
      rw [ellipticKummerBlockHom_elliptic]
      rfl

end LevelEllipticCoframeChart
end Bertrand325
