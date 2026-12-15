module

public import Bertrand325.WeierstrassAffineTrivialization
public import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Topology UpperHalfPlane PeriodPair
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry unitInterval

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A point with the two affine Weierstrass coordinates of the uniformization
is the actual projective point of the uniformization. -/
theorem cubicPoint_eq_uniformization_of_coordinates {S : Scheme.{0}}
    (C : MixedTate.Elliptic.Cubic S) (b : S.pt ℂ) (p : C.space.X.pt ℂ) {z : ℂ}
    (hb : C.space.π.pt p = b) (ha : p.support ∈ C.aff)
    (hz : z ∉ (C.pair b).lattice) (hx : p.eval C.x = ℘[C.pair b] z)
    (hy : p.eval C.y = ℘'[C.pair b] z) : p = C.e b z :=
  C.unique_point (hb.trans (C.π_e ..).symm) (C.aff_local_iff.mpr ⟨ha, hx, hy⟩)
    (C.rep_e hz)

/-- The pole-free shifted lift of the two positive coordinate loops. -/
def torusStraightLift (i : Fin 2) (t : ℝ) : ℝ × ℝ :=
  if i = 0 then (t, 1/2) else (1/2, t)

def torusCircleProjection (i : Fin 2) : C(PuncturedUnitTorus, UnitAddCircle) :=
  if i = 0 then ⟨fun u => u.val.1, continuous_fst.comp continuous_subtype_val⟩
  else ⟨fun u => u.val.2, continuous_snd.comp continuous_subtype_val⟩

theorem torusStraightLift_winding {Y : Type} [TopologicalSpace Y]
    (g : C(Y, PuncturedUnitTorus)) (ℓ : Fin 2 → (x : Y) × Path x x)
    (h : ∀ i t, (g ((ℓ i).2 t)).val = realTorusQuotient (torusStraightLift i t)) :
    (∀ j, AddCircle.windingNumber
      (.of (.mk ((ℓ j).2.map (((torusCircleProjection j).comp g).continuous)))) = 1) ∧
    (∀ i j, i ≠ j → ∀ t, torusCircleProjection j (g ((ℓ i).2 t)) =
      torusCircleProjection j (g (ℓ i).1)) := by
  constructor
  · intro j
    have hWind := AddCircle.windingNumber_eq_div
      ((ℓ j).2.map ((torusCircleProjection j).comp g).continuous)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(I, ℝ)) (by
        funext t
        change _ = torusCircleProjection j (g ((ℓ j).2 t))
        fin_cases j
        · change _ = (g ((ℓ 0).2 t)).val.1
          rw [h]
          rfl
        · change _ = (g ((ℓ 1).2 t)).val.2
          rw [h]
          rfl)
    have hOne :
        (AddCircle.windingNumber (p := 1)
          (.of (.mk ((ℓ j).2.map (((torusCircleProjection j).comp g).continuous)))) : ℝ) = 1 := by
      simpa using hWind
    exact_mod_cast hOne
  · intro i j hij t
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change (g ((ℓ 0).2 t)).val.2 = (g (ℓ 0).1).val.2
      have h₀ := h 0 0
      rw [(ℓ 0).2.source] at h₀
      rw [h, h₀]
      rfl
    · change (g ((ℓ 1).2 t)).val.1 = (g (ℓ 1).1).val.1
      have h₀ := h 1 0
      rw [(ℓ 1).2.source] at h₀
      rw [h, h₀]
      rfl
    · exact (hij rfl).elim

variable {S : Scheme.{0}} [IsLocallyNoetherian S]
variable {T : Type} [TopologicalSpace T]

/-- In a coordinate-preserving probe trivialization, a straight shifted
affine lattice loop projects to the same fixed punctured-torus loop in
every fiber. -/
theorem cubicProbeStraightLoop_projection (C : MixedTate.Elliptic.Cubic S)
    (b : C(T, S.pt ℂ)) (τ : T → ℍ) (w : T → ℂ)
    (e : (SFT.anProbe b).obj (C.space.openSub C.aff) ≃ₜ T × PuncturedUnitTorus)
    (he : ∀ u, (e u).1 = u.val.2)
    (hc : ∀ (u : (SFT.anProbe b).obj (C.space.openSub C.aff)) (x : ℝ × ℝ),
      (C.space.openImm C.aff).hom.pt u.val.1 =
        C.e (b u.val.2) (w u.val.2 * latticeRealCoordinates (τ u.val.2) x) →
        (e u).2.val = realTorusQuotient x)
    (t : T) (ℓ : Fin 2 → (x : (SFT.anFunctor (b t)).obj (C.space.openSub C.aff)) × Path x x)
    (h : ∀ i u, (C.space.openImm C.aff).hom.pt ((ℓ i).2 u).val =
      C.e (b t) (w t * latticeRealCoordinates (τ t) (torusStraightLift i u))) :
    ∀ i u, (probeFibreHomeomorph _ b e he t ((ℓ i).2 u)).val =
      realTorusQuotient (torusStraightLift i u) := by
  intro i u
  exact hc ⟨(((ℓ i).2 u).val, t), ((ℓ i).2 u).property⟩ (torusStraightLift i u) (h i u)

end Bertrand325
