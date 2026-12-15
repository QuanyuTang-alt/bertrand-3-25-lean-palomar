module

public import Bertrand325.CohomologyComparisonAnalytic
public import Bertrand325.PrincipalGeometricChart
public import Bertrand325.LevelComparisonCoordinates
public import Bertrand325.LevelLatticeAnchor
public import Bertrand325.GeometricComparisonForJointPeriods

@[expose] public noncomputable section

namespace Bertrand325

open Matrix MvPolynomial
open scoped UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {n : ℕ} (I : E) (hI : I ^ 2 = -1) (τ : Fin n → ℍ)

local notation "d" => ellipticLevelOpenPolynomial E (Fin n)
local notation "p₀" => ellipticLevelLatticeAnchor I hI τ
local notation "H" => ellipticLevelHall E I hI τ
local notation "B" => (Option (Fin n × Fin 2) ⊕ (Fin n × Fin 3))

/-- Local marked coframes of the top-degree elliptic cohomologies at the
normalized anchor of the actual affine level family. -/
structure LevelEllipticCoframeChart where
  frame : Fin n → TopCohomologyFrame H (Fin 2)
  domain : Set ((Fin n × Fin 2) → ℂ)
  open_domain : IsOpen domain
  anchor_mem : p₀.1 ∈ domain
  mark : domain → (H).Mark
  continuous_mark : Continuous mark
  mark_anchor : mark ⟨p₀.1, anchor_mem⟩ = (H).zero
  base (x : domain) : polynomialOpenPointCoordinates d ((H).loc (mark x)) = x.1
  periodParameters : ((Fin n × Fin 2) → ℂ) → Fin n → ℂ × ℂ
  period_domain (x : domain) (i : Fin n) : periodParameters x.1 i ∈ markedPeriodDomain
  anchor_period (i : Fin n) : periodParameters p₀.1 i = (1, (τ i : ℂ))
  analytic_period (x : domain) (i : Fin n) :
    AnalyticAt ℂ (fun y j k => (movingEllipticComparisonExtension (periodParameters y i)).val j k) x.1
  coefficients (x : domain) (i : Fin n) :
    let P := markedPeriodPair ⟨periodParameters x.1 i, period_domain x i⟩
    let f := (H).loc (mark x)
    f (ellipticLevelCoefficient I i 0) = -P.g₂ / 4 ∧
      f (ellipticLevelCoefficient I i 1) = -P.g₃ / 4
  periods (x : domain) (i : Fin n) :
    (frame i).data.comparison (mark x) =
      glDual (movingEllipticComparisonExtension (periodParameters x.1 i))
  anchor_hodge (i : Fin n) : (frame i).data.fiber (H).zero = (ellipticComputedMHS (τ i)).dual

namespace LevelEllipticCoframeChart

variable {I hI τ} (A : LevelEllipticCoframeChart I hI τ)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : ι → ℂ)

def coframes : CohomologyFrameData H (ellipticKummerSumIndex ι n) :=
  jointCohomologyData (fun i => (A.frame i).data) (kummerCohomologyData H L)

def matrix (x : (Fin n × Fin 2) → ℂ) : GL (ellipticKummerSumIndex ι n ⊕ Unit) ℂ :=
  glSum (ellipticKummerBlockHom n
      ((fun i => glDual (movingEllipticComparisonExtension (A.periodParameters x i))),
        glDual (kummerComputedComparison L)),
    (CohomologyFrameData.tate H 1).comparison (H).zero)

theorem matrix_eq (x : A.domain) :
    A.matrix L x.1 = ((A.coframes L).sum (CohomologyFrameData.tate H 1)).comparison (A.mark x) := by
  simp only [matrix, CohomologyFrameData.sum, coframes, jointCohomologyData_comparison]
  simp_rw [A.periods]
  rfl

theorem matrix_analytic (x : A.domain) :
    AnalyticAt ℂ (fun y i j => (A.matrix L y).val i j) x.1 :=
  analyticAt_glSum _ _
    (analyticAt_ellipticKummerBlock _ _ (fun i => analyticAt_glDual_finTwo _ (A.analytic_period x i))
      analyticAt_const) analyticAt_const

def baseExtra (ij : Fin n × Fin 3) : (H).A :=
  levelWeierstrassGraphCoordinate E I hI (.inr ij)

def comparisonChart : GeometricComparisonChart (β := B) (A.coframes L) :=
  principalComparisonChart d ellipticLevelOpenPolynomial_ne_zero p₀
    (A.coframes L) (baseExtra (I := I) (hI := hI) (τ := τ))
    A.domain A.open_domain A.mark A.continuous_mark A.base
    (A.matrix L) (A.matrix_eq L) (A.matrix_analytic L)

def center : (A.comparisonChart L).domain :=
  ⟨principalComparisonBase d ellipticLevelOpenPolynomial_ne_zero p₀
    (baseExtra (I := I) (hI := hI) (τ := τ)) (H).a, by
    refine ⟨?_, ⟨(H).a, rfl⟩⟩
    change polynomialOpenPointCoordinates d (H).a ∈ A.domain
    have hp : polynomialOpenPointCoordinates d (H).a = p₀.1 :=
      congrArg Subtype.val ((polynomialOpenPointHomeomorph d).apply_symm_apply p₀)
    rw [hp]
    exact A.anchor_mem⟩

end LevelEllipticCoframeChart

end Bertrand325
