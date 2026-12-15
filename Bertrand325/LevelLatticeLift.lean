module

public import Bertrand325.LevelLatticeCoordinates
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry MvPolynomial UpperHalfPlane
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open PeriodBounds.MarkedSystems
open scoped Topology

variable {κ : Type} [Fintype κ] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ)

local notation "d" => ellipticLevelOpenPolynomial E κ
local notation "H" => ellipticLevelHall E I hI τ
local notation "p₀" => ellipticLevelLatticeAnchor I hI τ

/-- A connected local lift of the ordinary algebraic level parameters,
carrying the specified holomorphic lattice basis through the anchor. -/
structure LevelLatticeLift where
  domain : Set ((κ × Fin 2) → ℂ)
  open_domain : IsOpen domain
  pathConnected_domain : IsPathConnected domain
  anchor_mem : p₀.1 ∈ domain
  mark : C(domain, (H).Mark)
  mark_anchor : mark ⟨p₀.1, anchor_mem⟩ = (H).zero
  base (x : domain) : polynomialOpenPointCoordinates d ((H).loc (mark x)) = x.1
  parameters : ((κ × Fin 2) → ℂ) → κ → ℂ × ℂ
  parameters_domain (x : domain) (i : κ) : parameters x.1 i ∈ markedPeriodDomain
  parameters_anchor (i : κ) : parameters p₀.1 i = (1, (τ i : ℂ))
  parameters_analytic (x : domain) (i : κ) :
    AnalyticAt ℂ (fun y => parameters y i) x.1
  matrix_analytic (x : domain) (i : κ) :
    AnalyticAt ℂ (fun y => markedPeriodMatrix (parameters y i)) x.1
  invariants (x : domain) (i : κ) :
    periodLatticeCoordinateMap (parameters x.1 i) = ellipticLevelRawInvariants I x.1 i

theorem levelLatticeLift_exists : Nonempty (LevelLatticeLift I hI τ) := by
  have hp : polynomialOpenPointCoordinates d (H).a = p₀.1 :=
    congrArg Subtype.val ((polynomialOpenPointHomeomorph d).apply_symm_apply p₀)
  obtain ⟨V, hV, hpV, m, hm, hm₀, hmBase⟩ :=
    exists_polynomialOpenMarkingChart E d ellipticLevelOpenPolynomial_ne_zero p₀ (H).zero
  change polynomialOpenPointCoordinates d ((H).loc (H).zero) ∈ V at hpV
  rw [(H).loc_zero, hp] at hpV
  obtain ⟨U, hU, hpU, a, ha₀, hInv, ha, hMatrix⟩ :=
    exists_ellipticLevelAnalyticMarkings I p₀.1 τ (ellipticLevelRawInvariants_at_anchor I hI τ)
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp (hV.inter hU) p₀.1 ⟨hpV, hpU⟩
  let B := Metric.ball p₀.1 ε
  let j : B → V := fun x => ⟨x.1, (hεsub x.2).1⟩
  let f : C(B, (H).Mark) := ⟨m ∘ j, hm.comp (continuous_subtype_val.subtype_mk _)⟩
  refine ⟨{
    domain := B
    open_domain := Metric.isOpen_ball
    pathConnected_domain := Metric.isPathConnected_ball hε
    anchor_mem := Metric.mem_ball_self hε
    mark := f
    mark_anchor := ?_
    base := fun x => hmBase (j x)
    parameters := a
    parameters_domain := fun x i => (hInv x.1 (hεsub x.2).2 i).1
    parameters_anchor := ha₀
    parameters_analytic := fun x i => ha x.1 (hεsub x.2).2 i
    matrix_analytic := fun x i => hMatrix x.1 (hεsub x.2).2 i
    invariants := fun x i => (hInv x.1 (hεsub x.2).2 i).2
  }⟩
  have he : j ⟨p₀.1, Metric.mem_ball_self hε⟩ =
      ⟨polynomialOpenPointCoordinates d ((H).loc (H).zero), by rw [(H).loc_zero, hp]; exact hpV⟩ := by
    apply Subtype.ext
    exact ((congrArg (polynomialOpenPointCoordinates d) (H).loc_zero).trans hp).symm
  change m (j _) = _
  rw [he]
  exact hm₀

end Bertrand325
