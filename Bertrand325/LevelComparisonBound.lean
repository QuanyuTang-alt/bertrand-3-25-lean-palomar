module

public import Bertrand325.LevelPeriodReadout

@[expose] public noncomputable section

namespace Bertrand325

open Matrix Set MvPolynomial
open scoped UpperHalfPlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {n : ℕ} {I : E} {hI : I ^ 2 = -1} {τ : Fin n → ℍ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace LevelEllipticCoframeChart

variable (A : LevelEllipticCoframeChart I hI τ) (L : ι → ℂ)

local notation "d" => ellipticLevelOpenPolynomial E (Fin n)
local notation "p₀" => ellipticLevelLatticeAnchor I hI τ
local notation "H" => ellipticLevelHall E I hI τ
local notation "C" => A.comparisonChart L
local notation "χ" => A.center L
local notation "q" => GeometricComparisonChart.framedPoint C χ

theorem center_variables : (A.domainOfFrame L χ).1 = p₀.1 :=
  congrArg Subtype.val ((polynomialOpenPointHomeomorph d).apply_symm_apply p₀)

theorem center_mark : (C).mark χ = (H).zero := by
  change A.mark (A.domainOfFrame L χ) = (H).zero
  have hx : A.domainOfFrame L χ = ⟨p₀.1, A.anchor_mem⟩ :=
    Subtype.ext (A.center_variables L)
  exact (congrArg A.mark hx).trans A.mark_anchor

theorem center_periodPair (i : Fin n) : A.periodPair L χ i = nomePeriodPair (τ i) := by
  change markedPeriodPair ⟨A.periodParameters (A.domainOfFrame L χ).1 i, _⟩ = _
  have hx : (⟨A.periodParameters (A.domainOfFrame L χ).1 i,
      A.period_domain (A.domainOfFrame L χ) i⟩ : markedPeriodDomain) =
      ⟨(1, (τ i : ℂ)), one_ne_zero, (τ i).im_pos⟩ :=
    Subtype.ext (by
      change A.periodParameters (A.domainOfFrame L χ).1 i = (1, (τ i : ℂ))
      exact (congrArg (fun x => A.periodParameters x i) (A.center_variables L)).trans (A.anchor_period i))
  rw [hx, markedPeriodPair_at_normalized]

theorem center_readout :
    comparisonCoordinateProjection (A.readout L) q =
      ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i)) := by
  rw [A.readout_eq]
  exact congrArg (ellipticPeriodGraphPoint L) (funext (A.center_periodPair L))

theorem readout_graph : Set.MapsTo (comparisonCoordinateProjection (A.readout L)) (C).graph
    (Set.range (ellipticPeriodGraphPoint L (κ := Fin n))) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨A.periodPair L x, (A.readout_eq L x).symm⟩

theorem readout_finite_fiber :
    ((C).graph ∩ {w | comparisonCoordinateProjection (A.readout L) w =
      comparisonCoordinateProjection (A.readout L) q}).Finite := by
  let F := {f : EllipticLevelBase E (Fin n) →ₐ[E] ℂ | ∀ i,
    f (ellipticLevelCoefficient I i 0) = (H).a (ellipticLevelCoefficient I i 0) ∧
    f (ellipticLevelCoefficient I i 1) = (H).a (ellipticLevelCoefficient I i 1)}
  let u (f : EllipticLevelBase E (Fin n) →ₐ[E] ℂ) :=
    fun j => f (levelWeierstrassGraphCoordinate E I hI j)
  have hF : F.Finite := ellipticLevelPoints_finite I hI _ _
  apply (C).finite_graph_subset_of_finite_base Set.inter_subset_left (hF.image u)
  rintro w ⟨⟨x, rfl⟩, hx⟩
  let f := Sol.equivAlgHom ((H).loc ((C).mark x))
  refine ⟨f, ?_, ?_⟩
  · have h (i : Fin n) (j : Fin 3) :
        f (levelWeierstrassGraphCoordinate E I hI (.inr (i, j))) =
        Sol.equivAlgHom (H).a (levelWeierstrassGraphCoordinate E I hI (.inr (i, j))) := by
      have he := congrFun hx (ellipticGraphBaseIndex (ι := ι) (i, j))
      have hc := (C).base_eq x (.inr (i, j))
      have hd := (C).base_eq χ (.inr (i, j))
      rw [A.center_mark L, Hall.loc_zero] at hd
      have hread : A.readout L (ellipticGraphBaseIndex (ι := ι) (i, j)) = .inl (.inr (i, j)) := by
        fin_cases j <;> rfl
      have he' : x.1 (.inr (i, j)) = χ.1 (.inr (i, j)) := by
        simpa only [comparisonCoordinateProjection, Function.comp_apply, hread,
          GeometricComparisonChart.framedPoint, Sum.elim_inl] using he
      exact hc.trans (he'.trans hd.symm)
    exact levelGraphCoordinates_coefficients I hI h
  · funext j
    exact (C).base_eq x j

theorem center_hodge :
    (C).hodge χ.1 =
        (ellipticKummerSumMHS τ L).dual.sum ((CohomologyFrameData.tate H 1).fiber (H).zero) := by
  rw [GeometricComparisonChart.hodge, dif_pos χ.2, CohomologyFrameData.sum]
  change ((A.coframes L).fiber ((C).mark χ)).sum _ = _
  rw [A.center_mark]
  rw [coframes, jointCohomologyData_hodge _ L (H).zero τ A.anchor_hodge]

end LevelEllipticCoframeChart
end Bertrand325
