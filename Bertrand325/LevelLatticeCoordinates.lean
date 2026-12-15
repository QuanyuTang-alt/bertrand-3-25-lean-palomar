module

public import Bertrand325.EllipticLevelAnalyticChart
public import Bertrand325.LevelLatticeAnchor
public import Bertrand325.PolynomialOpenMarkingChart
public import Bertrand325.LevelHallAnchorPattern

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry MvPolynomial UpperHalfPlane
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open PeriodBounds.MarkedSystems
open scoped AlgebraicGeometry Topology

variable {κ : Type} [Fintype κ] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ)

local notation "d" => ellipticLevelOpenPolynomial E κ
local notation "H" => ellipticLevelHall E I hI τ
local notation "p₀" => ellipticLevelLatticeAnchor I hI τ

set_option backward.isDefEq.respectTransparency false in
theorem ellipticLevelRawInvariants_at_hallPoint (f : (H).Pt) (i : κ) :
    ellipticLevelRawInvariants I (polynomialOpenPointCoordinates d f) i =
      (-4 * f (ellipticLevelCoefficient I i 0), -4 * f (ellipticLevelCoefficient I i 1)) := by
  let f' : Sol (algebraMap E ℂ) (AffinePolynomialOpen d) := f
  let x := (polynomialOpenPointHomeomorph d) f'
  change ellipticLevelRawInvariants I x.1 i =
    (-4 * f' (ellipticLevelCoefficient I i 0), -4 * f' (ellipticLevelCoefficient I i 1))
  have h := ellipticLevelRawInvariants_eval I x i
  have he : affinePolynomialOpenPoint d x.1 x.2 = Sol.equivAlgHom f' := by
    calc
      _ = Sol.equivAlgHom ((polynomialOpenPointHomeomorph d).symm x) := (Equiv.apply_symm_apply _ _).symm
      _ = _ := congrArg Sol.equivAlgHom ((polynomialOpenPointHomeomorph d).symm_apply_apply f')
  dsimp only at h
  rw [he] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem ellipticLevelRawInvariants_at_anchor (i : κ) :
    ellipticLevelRawInvariants I p₀.1 i = ((nomePeriodPair (τ i)).g₂, (nomePeriodPair (τ i)).g₃) := by
  have hp : polynomialOpenPointCoordinates d (H).a = p₀.1 :=
    congrArg Subtype.val ((polynomialOpenPointHomeomorph d).apply_symm_apply p₀)
  rw [← hp, ellipticLevelRawInvariants_at_hallPoint I hI τ]
  have he := ellipticLevelHall_coefficients E I hI τ i
  change ((H).a (ellipticLevelCoefficient I i 0), (H).a (ellipticLevelCoefficient I i 1)) = _ at he
  calc
    _ = _ := congrArg (fun p : ℂ × ℂ => (-4 * p.1, -4 * p.2)) he
    _ = _ := by
      apply Prod.ext
      · change -4 * (-(nomePeriodPair (τ i)).g₂ / 4) = _
        ring
      · change -4 * (-(nomePeriodPair (τ i)).g₃ / 4) = _
        ring

set_option backward.isDefEq.respectTransparency false in
theorem levelPoint_coefficients_of_markedParameters (i : κ) (f : (H).Pt) (p : markedPeriodDomain)
    (he : periodLatticeCoordinateMap p.1 =
      ellipticLevelRawInvariants I (polynomialOpenPointCoordinates d f) i) :
    f (ellipticLevelCoefficient I i 0) = -(markedPeriodPair p).g₂ / 4 ∧
      f (ellipticLevelCoefficient I i 1) = -(markedPeriodPair p).g₃ / 4 := by
  rw [periodLatticeCoordinateMap_eq_markedInvariants, ellipticLevelRawInvariants_at_hallPoint I hI τ] at he
  have h₀ := congrArg Prod.fst he
  have h₁ := congrArg Prod.snd he
  change (markedPeriodPair p).g₂ = -4 * f (ellipticLevelCoefficient I i 0) at h₀
  change (markedPeriodPair p).g₃ = -4 * f (ellipticLevelCoefficient I i 1) at h₁
  constructor
  · calc
      _ = -(-4 * f (ellipticLevelCoefficient I i 0)) / 4 := by ring
      _ = _ := congrArg (fun z : ℂ => -z / 4) h₀.symm
  · calc
      _ = -(-4 * f (ellipticLevelCoefficient I i 1)) / 4 := by ring
      _ = _ := congrArg (fun z : ℂ => -z / 4) h₁.symm

end Bertrand325
