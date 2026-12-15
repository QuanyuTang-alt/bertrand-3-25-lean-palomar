module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiMarking
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import Bertrand325.IntegralPeriodColumnTransition

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Matrix MatrixGroups Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open scoped AlgebraicGeometry

variable {H : Hall} {X : Cell (SchFT H.A)} {i : ℤ} [Cell.HBFinite]
variable {n : Type} [Fintype n] [DecidableEq n]

private theorem fitsPeriod_moveBasis {s t : H.Pt} (e : s = t)
    (b : Basis n ℚ (X.HB (H.seat s) ℚ i)) (d : n → X.HN i)
    (P : GL n ℂ) (h : FitsPeriod (H.seat s) b d P) :
    FitsPeriod (H.seat t)
      (e ▸ b : Basis n ℚ (X.HB (H.seat t) ℚ i)) d P := by
  subst t
  exact h

private theorem integral_moveBasis {s t : H.Pt} (e : s = t)
    (b : Basis n ℚ (X.HB (H.seat s) ℚ i))
    (h : X.IntegralBasis (H.seat s) i b) :
    X.IntegralBasis (H.seat t) i (e ▸ b : Basis n ℚ (X.HB (H.seat t) ℚ i)) := by
  subst t
  exact h

private theorem remark_eq_moveBasis {s t : H.Pt} (e : s = t)
    (b : Basis n ℚ (X.HB (H.seat s) ℚ i)) (j : n) :
    Marking.remark e (b j) = (e ▸ b : Basis n ℚ (X.HB (H.seat t) ℚ i)) j := by
  subst t
  rfl

/-- Descent of the native cohomological frame can be read from a single
column of the genuine periods, without an arithmetic period panel. -/
theorem nativeMarking_levelFour_of_periodColumn
    (m : Marking H n X i) (d : n → X.HN i)
    (P : H.Mark → GL n ℂ)
    (hP : ∀ s, FitsPeriod (H.seat (H.loc s)) (m.b s) d (P s))
    (hInt : ∀ s, X.IntegralBasis (H.seat (H.loc s)) i (m.b s))
    (j₀ : n)
    (hLevel : ∀ s t : H.Mark, H.loc s = H.loc t →
      ∀ G : GL n ℤ, G.val.map (algebraMap ℤ ℂ) *ᵥ (P s).val.col j₀ = (P t).val.col j₀ →
        GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) G = 1)
    (s t : H.Mark) (e : H.loc s = H.loc t) :
    ∃ G : GL n ℤ, GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) G = 1 ∧
      ∀ j, Marking.remark e (m.b s j) = ∑ k, (G.val k j : ℚ) • m.b t k := by
  let a := (H.loc t).toRingHom
  let b := m.b t
  let c : Basis n ℚ (X.HB (H.seat (H.loc t)) ℚ i) := e ▸ m.b s
  have hperiod : FitsPeriod (H.seat (H.loc t)) c d (P s) :=
    fitsPeriod_moveBasis e (m.b s) d (P s) (hP s)
  have hL : Submodule.span ℤ (Set.range c) =
      LinearMap.range (X.castB (H.seat (H.loc t)) i ℤ ℚ) :=
    integral_moveBasis e (m.b s) (hInt s)
  have hL' : Submodule.span ℤ (Set.range b) =
      LinearMap.range (X.castB (H.seat (H.loc t)) i ℤ ℚ) := hInt t
  have ha : (Sp.map a).pt (Sp.pt (RingHom.id ℂ)) = H.seat (H.loc t) := by
    change _ = Sp.pt a
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  obtain ⟨G,hG,hcol⟩ := integralPeriodColumnTransition_withCoordinates
    b c d (P t) (P s) (hL'.trans hL.symm) (hP t) hperiod
    (RingHom.id ℂ) ha (X.isCart_bc (Sp.map a))
  refine ⟨G,hLevel s t e G (hcol j₀),fun j => ?_⟩
  calc
    Marking.remark e (m.b s j) = c j := remark_eq_moveBasis e (m.b s) j
    _ = ∑ k, b.toMatrix c k j • b k := (Basis.sum_toMatrix_smul_self b c j).symm
    _ = ∑ k, (G.val k j : ℚ) • m.b t k := by
      rw [← hG]
      rfl

end Bertrand325
