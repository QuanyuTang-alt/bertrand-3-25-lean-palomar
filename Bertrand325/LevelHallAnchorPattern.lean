module

public import Bertrand325.LevelWeierstrassFamily
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Unif
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.BettiBase
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory MatrixGroups PeriodPair UpperHalfPlane
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open scoped AlgebraicGeometry

variable {κ : Type} [Fintype κ] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

/-- The two marked orders of the nome basis give the identical lattice. -/
theorem stdPair_nomePeriodPair_lattice (τ : ℍ) : (stdPair τ).lattice = (nomePeriodPair τ).lattice := by
  change Submodule.span ℤ {(τ : ℂ), 1} = Submodule.span ℤ {1,(τ:ℂ)}
  rw [Set.pair_comm]

set_option backward.isDefEq.respectTransparency false in
/-- At its actual marked zero the level family specializes to the
normalized nome lattice. -/
theorem ellipticLevelHall_anchor_pattern (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ) (i : κ)
    (C : MixedTate.Elliptic.Cubic (Sp (EllipticLevelBase E κ)))
    (hp : C.p = Sp.raw (-4 * ellipticLevelCoefficient I i 0))
    (hq : C.q = Sp.raw (-4 * ellipticLevelCoefficient I i 1)) :
    let H := ellipticLevelHall E I hI τ
    C.Pattern (H.seat (H.loc H.zero)) (τ i) 1 := by
  let H := ellipticLevelHall E I hI τ
  let b : (Sp (EllipticLevelBase E κ)).pt ℂ := H.seat H.a
  let L := nomePeriodPair (τ i)
  change C.Pattern (H.seat (H.loc H.zero)) (τ i) 1
  rw [H.loc_zero]
  change C.Pattern b (τ i) 1
  apply (C.pattern_iff (b := b)).mpr
  refine ⟨one_ne_zero,?_⟩
  have e : (stdPair (τ i)).lattice = L.lattice := stdPair_nomePeriodPair_lattice (τ i)
  have hg₂ : (stdPair (τ i)).g₂ = L.g₂ := by rw [PeriodPair.g₂, PeriodPair.g₂, PeriodPair.G, PeriodPair.G, e]
  have hg₃ : (stdPair (τ i)).g₃ = L.g₃ := by rw [PeriodPair.g₃, PeriodPair.g₃, PeriodPair.G, PeriodPair.G, e]
  have hcoef := ellipticLevelHall_coefficients E I hI τ i
  have hA : H.a (ellipticLevelCoefficient I i 0) = (periodCubic L).a₄ := congrArg Prod.fst hcoef
  have hB : H.a (ellipticLevelCoefficient I i 1) = (periodCubic L).a₆ := congrArg Prod.snd hcoef
  rw [weave_apply,one_pow,one_pow,div_one,div_one,hg₂,hg₃]
  rw [hp,hq]
  apply Prod.ext
  · change L.g₂ = b.eval (Sp.raw (-4 * ellipticLevelCoefficient I i 0))
    rw [Sp.eval_raw]
    change L.g₂ = (Sp.pt H.a.toRingHom).toRingHom _
    rw [Sp.toRingHom_pt,map_mul,map_neg,map_ofNat]
    change L.g₂ = -4 * H.a (ellipticLevelCoefficient I i 0)
    rw [hA]
    change L.g₂ = -4 * (-L.g₂ / 4)
    ring
  · change L.g₃ = b.eval (Sp.raw (-4 * ellipticLevelCoefficient I i 1))
    rw [Sp.eval_raw]
    change L.g₃ = (Sp.pt H.a.toRingHom).toRingHom _
    rw [Sp.toRingHom_pt,map_mul,map_neg,map_ofNat]
    change L.g₃ = -4 * H.a (ellipticLevelCoefficient I i 1)
    rw [hB]
    change L.g₃ = -4 * (-L.g₃ / 4)
    ring

end Bertrand325
