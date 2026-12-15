module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Unif
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Topology Set UpperHalfPlane MatrixGroups Matrix
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

private theorem rowTimesPeriod_column {K : Type} [CommRing K] (f : K →+* ℂ)
    (M : Matrix (Fin 2) (Fin 2) K) (a : Fin 2 → K) (v : Fin 2 → ℂ) :
    dotProduct (fun i => f (a i)) (M.map f *ᵥ v) =
      dotProduct (fun i => f ((a ᵥ* M) i)) v := by
  rw [dotProduct_mulVec]
  congr 1
  exact (funext (RingHom.map_vecMul f M a)).symm

/-- A nonzero complex ratio is prevented from becoming real by real
independence of a lattice basis and any invertible real basis change. -/
theorem periodColumn_nonreal_of_integral (τ : ℍ) {w : ℂ} (hw : w ≠ 0)
    (G : GL (Fin 2) ℤ) {x y : ℂ}
    (hG : G.val.map (algebraMap ℤ ℂ) *ᵥ ![w * (τ : ℂ),w] = ![x,y]) :
    y ≠ 0 ∧ (x / y).im ≠ 0 := by
  let f := Complex.ofRealHom
  let M := G.val.map (algebraMap ℤ ℝ)
  have hM : IsUnit M := (GeneralLinearGroup.map (algebraMap ℤ ℝ) G).isUnit
  have hMF : M.map f = G.val.map (algebraMap ℤ ℂ) := by
    ext i j
    simp [M, f]
  let p : Fin 2 → ℂ := ![w * (τ : ℂ),w]
  have hbase : Function.Injective (fun a : Fin 2 → ℝ =>
      dotProduct (fun i => f (a i)) p) := by
    intro a b hab
    have hh : f (a 0) * (w * (τ : ℂ)) + f (a 1) * w =
        f (b 0) * (w * (τ : ℂ)) + f (b 1) * w := by
      simpa only [p,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hab
    have e : ((a 0 : ℝ) : ℂ) * (τ : ℂ) + (a 1 : ℂ) =
        ((b 0 : ℝ) : ℂ) * (τ : ℂ) + (b 1 : ℂ) := by
      apply mul_left_cancel₀ hw
      change _ = _
      dsimp only [f,Complex.ofRealHom_eq_coe] at hh
      linear_combination hh
    obtain ⟨ha,hb⟩ := indep_real τ e
    funext i
    fin_cases i <;> assumption
  have hxy : Function.Injective (fun a : Fin 2 → ℝ =>
      dotProduct (fun i => f (a i)) ![x,y]) := by
    intro a b hab
    rw [← hG, ← hMF] at hab
    change dotProduct (fun i => f (a i)) (M.map f *ᵥ p) =
      dotProduct (fun i => f (b i)) (M.map f *ᵥ p) at hab
    rw [rowTimesPeriod_column, rowTimesPeriod_column] at hab
    exact (vecMul_injective_of_isUnit hM) (hbase hab)
  have hy : y ≠ 0 := by
    intro hy
    have hh : dotProduct (fun i => f ((![0,1] : Fin 2 → ℝ) i)) ![x,y] =
        dotProduct (fun i => f ((0 : Fin 2 → ℝ) i)) ![x,y] := by
      simp [f,dotProduct,Fin.sum_univ_two,hy]
    have h := hxy hh
    exact one_ne_zero (congrFun h 1)
  refine ⟨hy,fun hi => ?_⟩
  have him : ((x/y).re : ℂ) = x/y := by
    apply Complex.ext <;> simp [hi]
  have hx : x = ((x/y).re : ℂ) * y := by rw [him, div_mul_cancel₀ _ hy]
  have ht : dotProduct (fun i => f ((![1,-(x/y).re] : Fin 2 → ℝ) i)) ![x,y] =
      dotProduct (fun i => f ((0 : Fin 2 → ℝ) i)) ![x,y] := by
    simp only [dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      Pi.zero_apply, map_one,map_zero,map_neg, one_mul, zero_mul,add_zero]
    change x + -((x/y).re : ℂ) * y = 0
    calc
      _ = ((x/y).re : ℂ) * y + -((x/y).re : ℂ) * y :=
        congrArg (fun z : ℂ => z + -((x/y).re : ℂ) * y) hx
      _ = 0 := by ring
  exact one_ne_zero (congrFun (hxy ht) 0)

/-- An integral change of basis leaves the period lattice unchanged. If
the new ratio is in the upper half-plane, this is its genuine pattern. -/
theorem cubicPattern_of_integralPeriodColumn {S : Scheme.{0}} (C : Cubic S) (b : S.pt ℂ)
    {τ σ : ℍ} {w v : ℂ} (h : C.Pattern b τ w)
    (G : GL (Fin 2) ℤ)
    (hG : G.val.map (algebraMap ℤ ℂ) *ᵥ ![w * (τ : ℂ),w] = ![v * (σ : ℂ),v]) :
    C.Pattern b σ v := by
  refine ⟨(periodColumn_nonreal_of_integral τ h.ne G hG).1,fun z => ?_⟩
  let f := algebraMap ℤ ℂ
  let p : Fin 2 → ℂ := ![w * (τ : ℂ),w]
  let q : Fin 2 → ℂ := ![v * (σ : ℂ),v]
  have hw : w ≠ 0 := h.ne
  have hv : v ≠ 0 := (periodColumn_nonreal_of_integral τ hw G hG).1
  have hOld (x : ℂ) :
      x ∈ (C.pair b).lattice ↔ ∃ a : Fin 2 → ℤ, dotProduct (fun i => f (a i)) p = x := by
    have hscale : x ∈ (C.pair b).lattice ↔ x / w ∈ lat τ := by
      simpa only [mul_comm w, div_mul_cancel₀ _ hw] using h.mem (x/w)
    rw [hscale,mem_lat]
    constructor
    · rintro ⟨m,n,hmn⟩
      refine ⟨![m,n],?_⟩
      simp only [p,f,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
      calc
        _ = w * ((m : ℂ) * (τ : ℂ) + n) := by
          change (m : ℂ) * (w * (τ : ℂ)) + (n : ℂ) * w = _
          ring
        _ = x := by rw [hmn, mul_comm w, div_mul_cancel₀ _ hw]
    · rintro ⟨a,ha⟩
      refine ⟨a 0,a 1, (eq_div_iff hw).mpr ?_⟩
      simp only [p,f,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at ha
      linear_combination ha
  have hNew (x : ℂ) :
      (∃ a : Fin 2 → ℤ, dotProduct (fun i => f (a i)) q = x) ↔ x/v ∈ lat σ := by
    rw [mem_lat]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨a 0,a 1,(eq_div_iff hv).mpr ?_⟩
      simp only [q,f,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at ha
      linear_combination ha
    · rintro ⟨m,n,hmn⟩
      refine ⟨![m,n],?_⟩
      simp only [q,f,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
      calc
        _ = v * ((m : ℂ) * (σ : ℂ) + n) := by
          change (m : ℂ) * (v * (σ : ℂ)) + (n : ℂ) * v = _
          ring
        _ = x := by rw [hmn, mul_comm v, div_mul_cancel₀ _ hv]
  rw [hOld, ← show (v*z)/v ∈ lat σ ↔ z ∈ lat σ by rw [mul_div_cancel_left₀ _ hv], ← hNew]
  change G.val.map f *ᵥ p = q at hG
  have hV : Function.Surjective (fun a : Fin 2 → ℤ => a ᵥ* G.val) := by
    intro a
    refine ⟨a ᵥ* (G⁻¹).val,?_⟩
    change (a ᵥ* (G⁻¹).val) ᵥ* G.val = a
    rw [vecMul_vecMul, Units.inv_mul, vecMul_one]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨u,rfl⟩ := hV a
    exact ⟨u, by rw [← hG,rowTimesPeriod_column,ha]⟩
  · rintro ⟨a,ha⟩
    exact ⟨a ᵥ* G.val, by rwa [← hG,rowTimesPeriod_column] at ha⟩

/-- The positive orientation at one mark extends over a connected marking
space when all unstably real ratios have already been excluded. -/
theorem periodColumn_positive_of_continuous {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (x y : C(T, ℂ)) (hy : ∀ t, y t ≠ 0) (hne : ∀ t, (x t / y t).im ≠ 0)
    (t₀ : T) (h₀ : 0 < (x t₀ / y t₀).im) : ∀ t, 0 < (x t / y t).im := by
  let r (t : T) := (x t / y t).im
  have Hr : Continuous r := Complex.continuous_im.comp (x.continuous.div y.continuous hy)
  have he : (r ⁻¹' Set.Ioi 0)ᶜ = r ⁻¹' Set.Iio 0 := by
    ext t
    simp only [Set.mem_compl_iff,Set.mem_preimage,Set.mem_Ioi,Set.mem_Iio,not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hne t), fun h => h.le⟩
  have hc : IsClopen (r ⁻¹' Set.Ioi 0) :=
    ⟨isOpen_compl_iff.mp (he.symm ▸ isOpen_Iio.preimage Hr), isOpen_Ioi.preimage Hr⟩
  intro t
  have ht : t ∈ r ⁻¹' Set.Ioi 0 :=
    (hc.eq_univ ⟨t₀,h₀⟩).symm ▸ Set.mem_univ t
  exact ht

end Bertrand325
