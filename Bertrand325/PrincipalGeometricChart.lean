module

public import Bertrand325.OpenAIComparisonGeometric
public import Bertrand325.PolynomialOpenMarkingChart

@[expose] public noncomputable section

namespace Bertrand325

open Matrix MvPolynomial
open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {σ ξ n : Type} [Fintype σ] [Fintype ξ] [Fintype n] [DecidableEq n]
  (d : MvPolynomial σ E) (hd : d ≠ 0) (x : complexPolynomialOpen d)

local notation "H" => polynomialOpenHall E d hd x
local notation "B" => Option σ ⊕ ξ

def polynomialOpenComparisonCoord (extra : ξ → AffinePolynomialOpen d) : B → AffinePolynomialOpen d :=
  Sum.elim (affinePolynomialOpenCoord d) extra

theorem polynomialOpenComparisonCoord_generates (extra : ξ → AffinePolynomialOpen d) :
    Algebra.adjoin E (Set.range (polynomialOpenComparisonCoord d extra)) = ⊤ := by
  apply top_unique
  rw [← affinePolynomialOpenCoord_adjoin d]
  apply Algebra.adjoin_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨.inl i, rfl⟩

def principalComparisonReadVariables (w : B → ℂ) : σ → ℂ :=
  fun i => w (.inl (some i))

def principalComparisonBase (extra : ξ → (H).A) (pt : (H).Pt) : B → ℂ :=
  fun j => pt (polynomialOpenComparisonCoord d extra j)

theorem principalComparisonReadVariables_base (extra : ξ → (H).A) (pt : (H).Pt) :
    principalComparisonReadVariables (principalComparisonBase d hd x extra pt) =
      polynomialOpenPointCoordinates d pt := rfl

theorem principalComparisonBase_injective (extra : ξ → (H).A) :
    Function.Injective (principalComparisonBase d hd x extra) := by
  intro a b hab
  apply (polynomialOpenPointHomeomorph d).injective
  exact Subtype.ext (congrArg principalComparisonReadVariables hab)

/-- A local lift on ordinary affine variables gives a chart on the closed
affine embedding of the same open subscheme, with its algebraic readouts. -/
def principalComparisonChart (P : CohomologyFrameData H n) (extra : ξ → (H).A)
    (U : Set (σ → ℂ)) (hU : IsOpen U)
    (m : U → (H).Mark) (hm : Continuous m)
    (hbase : ∀ u, polynomialOpenPointCoordinates d ((H).loc (m u)) = u.1)
    (c : (σ → ℂ) → GL (n ⊕ Unit) ℂ)
    (hc : ∀ u : U, c u.1 = (P.sum (CohomologyFrameData.tate H 1)).comparison (m u))
    (ha : ∀ u : U, AnalyticAt ℂ (fun y i j => (c y).val i j) u.1) :
    GeometricComparisonChart (β := B) P := by
  let e := principalComparisonBase d hd x extra
  let V := principalComparisonReadVariables ⁻¹' U ∩ Set.range e
  let read : V → U := fun y => ⟨principalComparisonReadVariables y.1, y.2.1⟩
  have hread : Continuous (principalComparisonReadVariables : (B → ℂ) → σ → ℂ) :=
    continuous_pi fun i => continuous_apply (Sum.inl (some i) : B)
  have hlinear (y : B → ℂ) :
      AnalyticAt ℂ (principalComparisonReadVariables : (B → ℂ) → σ → ℂ) y :=
    analyticAt_pi_iff.mpr fun i =>
      (ContinuousLinearMap.proj (Sum.inl (some i) : B) : (B → ℂ) →L[ℂ] ℂ).analyticAt y
  refine {
    coord := polynomialOpenComparisonCoord d extra
    generates := polynomialOpenComparisonCoord_generates d extra
    domain := V
    domainOpen := ⟨_, hU.preimage hread, rfl⟩
    mark := m ∘ read
    continuous_mark := hm.comp ((hread.comp continuous_subtype_val).subtype_mk _)
    base_eq := ?_
    comparison := c ∘ principalComparisonReadVariables
    comparison_eq := fun y => hc (read y)
    analytic_comparison := fun y => (ha (read y)).comp (f := principalComparisonReadVariables) (hlinear y.1)
  }
  intro y j
  obtain ⟨p, hp⟩ := y.2.2
  have hp' : (polynomialOpenPointHomeomorph d) ((H).loc (m (read y))) =
      polynomialOpenPointHomeomorph d p := by
    apply Subtype.ext
    exact (hbase (read y)).trans (congrArg principalComparisonReadVariables hp.symm)
  exact (congrFun (congrArg e ((polynomialOpenPointHomeomorph d).injective hp')) j).trans
    (congrFun hp j)

end Bertrand325
