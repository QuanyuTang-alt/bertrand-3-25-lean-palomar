module

public import Bertrand325.FlatProbeTransition
public import Bertrand325.IntegralPeriodColumnTransition

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Matrix Module Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

variable {H : Hall} {X : Cell (SchFT H.A)} {i : ℤ}
variable [Cell.HBFinite] {n : Type} [Fintype n] [DecidableEq n]

local notation "L" => H.seat.comp H.loc

/-- In the native cohomological gauge, periods on a flat probe differ
from the local affine calibration by one fixed rational gauge matrix. -/
theorem nativePeriods_equal_constantGauge_of_flatProbe
    {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (hX : X.Stiff (SFT.anOver (Sp H.A)) (.id _))
    (m : Marking H n X i) (d : n → X.HN i)
    (P : H.Mark → GL n ℂ)
    (hP : ∀ s, FitsPeriod (L s) (m.b s) d (P s))
    (a : C(T, H.Mark)) (c : ∀ t, Basis n ℚ (X.HB (L (a t)) ℚ i))
    (hc : ∀ (p : C(unitInterval, T)) j, ∃ z,
      ∀ u, X.evB ℚ i ((L).comp (a.comp p)) u rfl z = c (p u) j)
    (Q : T → GL n ℂ) (hQ : ∀ t, FitsPeriod (L (a t)) (c t) d (Q t))
    (hInt : ∀ t, Submodule.span ℤ (Set.range (m.b (a t))) = Submodule.span ℤ (Set.range (c t)))
    (t₀ : T) :
    ∀ t, (P (a t)).val =
      ((m.b (a t₀)).toMatrix (c t₀)).map (algebraMap ℚ ℂ) * (Q t).val := by
  let B (t : T) := (c t).toMatrix (m.b (a t))
  let A (t : T) := (m.b (a t)).toMatrix (c t)
  have hm (t : T) : B t = B t₀ := geometricMarking_toMatrix_eq_of_pathwiseFlat hX m a c hc t₀ t
  have hA (t : T) : A t = A t₀ := by
    have e (u : T) : A u * B u = 1 := Basis.toMatrix_mul_toMatrix_flip (m.b (a u)) (c u)
    have e₀ : B t₀ * A t₀ = 1 := Basis.toMatrix_mul_toMatrix_flip (c t₀) (m.b (a t₀))
    calc
      A t = A t * (B t₀ * A t₀) := by rw [e₀,mul_one]
      _ = (A t * B t) * A t₀ := by rw [Matrix.mul_assoc,hm t]
      _ = A t₀ := by rw [e,one_mul]
  intro t
  let f := (H.loc (a t)).toRingHom
  have hf : (Sp.map f).pt (Sp.pt (RingHom.id ℂ)) = L (a t) := by
    change _ = Sp.pt f
    rw [Sp.map_pt,Sp.toRingHom_pt,RingHom.id_comp]
  obtain ⟨G,hG,hcol⟩ := integralPeriodColumnTransition_withCoordinates (m.b (a t)) (c t) d
    (P (a t)) (Q t) (hInt t) (hP _) (hQ t) (RingHom.id ℂ) hf (X.isCart_bc (Sp.map f))
  have g : G.val.map (algebraMap ℤ ℂ) = (A t₀).map (algebraMap ℚ ℂ) := by
    rw [← hA t]
    change _ = (A t).map (algebraMap ℚ ℂ)
    have he : G.val.map (algebraMap ℤ ℚ) = A t := hG
    rw [← he]
    ext j k
    simp only [Matrix.map_apply]
    push_cast
    rfl
  ext j k
  have hk := congrFun (hcol k) j
  rw [g,← Matrix.col_mul_eq_mulVec_col] at hk
  exact hk.symm

/-- Continuity of the calibrated period matrices transfers to the native
cohomological gauge on the actual marked probe. -/
theorem nativePeriods_continuous_of_flatProbe
    {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (hX : X.Stiff (SFT.anOver (Sp H.A)) (.id _))
    (m : Marking H n X i) (d : n → X.HN i)
    (P : H.Mark → GL n ℂ)
    (hP : ∀ s, FitsPeriod (L s) (m.b s) d (P s))
    (a : C(T, H.Mark)) (c : ∀ t, Basis n ℚ (X.HB (L (a t)) ℚ i))
    (hc : ∀ (p : C(unitInterval, T)) j, ∃ z,
      ∀ u, X.evB ℚ i ((L).comp (a.comp p)) u rfl z = c (p u) j)
    (Q : T → GL n ℂ) (hQ : ∀ t, FitsPeriod (L (a t)) (c t) d (Q t))
    (hInt : ∀ t, Submodule.span ℤ (Set.range (m.b (a t))) = Submodule.span ℤ (Set.range (c t)))
    (t₀ : T) (hq : Continuous (fun t => (Q t).val)) :
    Continuous (fun t => (P (a t)).val) := by
  rw [funext (nativePeriods_equal_constantGauge_of_flatProbe hX m d P hP a c hc Q hQ hInt t₀)]
  exact continuous_const.mul hq

end Bertrand325
