module

public import Bertrand325.NativeMarkingLevel
public import Bertrand325.WeierstrassGeometricLevelFour
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Matrix MatrixGroups Module PeriodPair Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open scoped AlgebraicGeometry Matrix

variable {E κ : Type} [Field E] [CharZero E] [Fintype κ]
variable {H : Hall} {X : Cell (SchFT H.A)} {i : ℤ} [Cell.HBFinite]

set_option backward.isDefEq.respectTransparency false in
/-- The period column of a marked elliptic factor inherits level four
from the two genuine algebraic torsion sections over the level base. -/
theorem nativeEllipticMarking_levelFour [PathConnectedSpace H.Mark]
    (I : E) (hI : I ^ 2 = -1) (l : κ)
    (b : C(H.Mark, (Sp (EllipticLevelBase E κ)).pt ℂ))
    (hb : ∀ s t : H.Mark, H.loc s = H.loc t → b s = b t)
    (m : Marking H (Fin 2) X i) (ω : Fin 2 → X.HN i)
    (P : H.Mark → GL (Fin 2) ℂ)
    (hP : ∀ s, FitsPeriod (H.seat (H.loc s)) (m.b s) ω (P s))
    (hInt : ∀ s, X.IntegralBasis (H.seat (H.loc s)) i (m.b s))
    (hCont : Continuous (fun s => (P s).val))
    (hCol : ∀ s, ∃ (τ : ℍ) (w : ℂ), (ellipticLevelCubic I hI l).Pattern (b s) τ w ∧
      ∃ G : GL (Fin 2) ℤ, G.val.map (algebraMap ℤ ℂ) *ᵥ ![w*(τ:ℂ),w] = (P s).val.col 0)
    (s₀ : H.Mark) (h₀ : 0 < ((P s₀).val 0 0 / (P s₀).val 1 0).im)
    (s t : H.Mark) (e : H.loc s = H.loc t) :
    ∃ G : GL (Fin 2) ℤ, GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) G = 1 ∧
      ∀ j, Marking.remark e (m.b s j) = ∑ k, (G.val k j : ℚ) • m.b t k := by
  apply nativeMarking_levelFour_of_periodColumn m ω P hP hInt 0 ?_ s t e
  intro u v h Gu hGu
  let x : C(H.Mark, ℂ) := ⟨fun s => (P s).val 0 0, (continuous_apply 0).comp ((continuous_apply 0).comp hCont)⟩
  let y : C(H.Mark, ℂ) := ⟨fun s => (P s).val 1 0, (continuous_apply 0).comp ((continuous_apply 1).comp hCont)⟩
  have hvec (p : H.Mark) : ![x p,y p] = (P p).val.col 0 := by
    ext j
    fin_cases j <;> rfl
  have hInt' (p : H.Mark) : ∃ (τ : ℍ) (w : ℂ), (ellipticLevelCubic I hI l).Pattern (b p) τ w ∧
      ∃ G : GL (Fin 2) ℤ, G.val.map (algebraMap ℤ ℂ) *ᵥ ![w*(τ:ℂ),w] = ![x p,y p] := by
    rw [hvec]
    exact hCol p
  let M := GeneralLinearGroup.map (Int.castRingHom ℚ) Gu
  have hMM : M.val.map (algebraMap ℚ ℂ) = Gu.val.map (algebraMap ℤ ℂ) := by
    ext j k
    change ((Gu.val j k : ℚ) : ℂ) = (Gu.val j k : ℂ)
    push_cast
    rfl
  have hM : M.val.map (algebraMap ℚ ℂ) *ᵥ ![x u,y u] = ![x v,y v] := by
    rw [hvec,hvec,hMM]
    exact hGu
  obtain ⟨G,hGM,hMod⟩ := ellipticLevelFour_periodShift I hI l b x y hInt' s₀ h₀ u v (hb u v h) M hM
  have e : G = Gu := Units.map_injective
    (Matrix.map_injective (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℚ)))) hGM
  exact e ▸ hMod

end Bertrand325
