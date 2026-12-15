module

public import Bertrand325.NativeMarkingLevel
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Matrix MatrixGroups Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open scoped AlgebraicGeometry Matrix

/-- The permutation exchanging the real and nonreal marked periods. -/
def ellipticBettiSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

@[simp] theorem ellipticBettiSwap_zero : ellipticBettiSwap 0 = 1 := Equiv.swap_apply_left ..
@[simp] theorem ellipticBettiSwap_one : ellipticBettiSwap 1 = 0 := Equiv.swap_apply_right ..
@[simp] theorem ellipticBettiSwap_symm : ellipticBettiSwap.symm = ellipticBettiSwap := Equiv.symm_swap ..

/-- The integral coordinate change for the two orientations of ordering. -/
def ellipticBettiSwapGL (R : Type) [CommRing R] : GL (Fin 2) R where
  val := !![0,1;1,0]
  inv := !![0,1;1,0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

@[simp] theorem ellipticBettiSwapGL_mul (R : Type) [CommRing R] :
    ellipticBettiSwapGL R * ellipticBettiSwapGL R = 1 :=
  Units.ext (ellipticBettiSwapGL R).val_inv

@[simp] theorem ellipticBettiSwapGL_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    GeneralLinearGroup.map f (ellipticBettiSwapGL R) = ellipticBettiSwapGL S := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ellipticBettiSwapGL]

@[simp] theorem ellipticBettiSwapGL_mul_apply {R : Type} [CommRing R]
    (Q : GL (Fin 2) R) (i j : Fin 2) :
    (ellipticBettiSwapGL R * Q).val i j = Q.val (ellipticBettiSwap i) j := by
  fin_cases i <;> simp [ellipticBettiSwapGL,Matrix.mul_apply,Fin.sum_univ_two]

@[simp] theorem ellipticBettiSwapGL_right_apply {R : Type} [CommRing R]
    (Q : GL (Fin 2) R) (i j : Fin 2) :
    (Q * ellipticBettiSwapGL R).val i j = Q.val i (ellipticBettiSwap j) := by
  fin_cases j <;> simp [ellipticBettiSwapGL,Matrix.mul_apply,Fin.sum_univ_two]

variable {H : Hall} {X : Cell (SchFT H.A)} {i : ℤ}

/-- The same flat geometric marking in the reverse coordinate order. -/
def swapEllipticMarking (m : Marking H (Fin 2) X i) : Marking H (Fin 2) X i where
  b s := (m.b s).reindex ellipticBettiSwap
  flat p j := by simpa only [Basis.reindex_apply,ellipticBettiSwap_symm] using m.flat p (ellipticBettiSwap j)

@[simp] theorem swapEllipticMarking_apply (m : Marking H (Fin 2) X i) (s : H.Mark) (j : Fin 2) :
    (swapEllipticMarking m).b s j = m.b s (ellipticBettiSwap j) := by
  simp [swapEllipticMarking]

/-- Left multiplication by the row swap gives the same period class in
the reordered Betti basis. -/
theorem fitsPeriod_swapElliptic {x : (Sp H.A).pt ℂ}
    (b : Basis (Fin 2) ℚ (X.HB x ℚ i)) (d : Fin 2 → X.HN i) (P : GL (Fin 2) ℂ)
    (hP : FitsPeriod x b d P) :
    FitsPeriod x (b.reindex ellipticBettiSwap) d (ellipticBettiSwapGL ℂ * P) := by
  intro k _ σ f Y u e hu j
  have hb : betti (b.reindex ellipticBettiSwap) ((ellipticBettiSwapGL ℂ * P).val.col j) =
      betti b (P.val.col j) := by
    simp only [betti,Fintype.linearCombination_apply,Fin.sum_univ_two,Basis.reindex_apply,
      ellipticBettiSwap_symm,Matrix.col_apply,ellipticBettiSwapGL_mul_apply,
      ellipticBettiSwap_zero,ellipticBettiSwap_one]
    exact add_comm ..
  rw [hb]
  exact hP σ u e hu j

/-- Reordering the geometric marking conjugates its level-four shifts by
the same integral permutation, preserving the level condition. -/
theorem swapEllipticMarking_level (m : Marking H (Fin 2) X i)
    (s t : H.Mark) (e : H.loc s = H.loc t)
    (h : ∃ G : GL (Fin 2) ℤ,
      GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) G = 1 ∧
      ∀ j, Marking.remark e (m.b s j) = ∑ k, (G.val k j : ℚ) • m.b t k) :
    ∃ G : GL (Fin 2) ℤ, GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) G = 1 ∧
      ∀ j, Marking.remark e ((swapEllipticMarking m).b s j) = ∑ k, (G.val k j : ℚ) • (swapEllipticMarking m).b t k := by
  obtain ⟨G,hG,hc⟩ := h
  refine ⟨ellipticBettiSwapGL ℤ * G * ellipticBettiSwapGL ℤ, ?_,?_⟩
  · simp only [map_mul,hG,ellipticBettiSwapGL_map,mul_one,ellipticBettiSwapGL_mul]
  · intro j
    simp only [swapEllipticMarking_apply,ellipticBettiSwapGL_right_apply,
      ellipticBettiSwapGL_mul_apply,Fin.sum_univ_two,ellipticBettiSwap_zero,ellipticBettiSwap_one]
    rw [hc]
    simp only [Fin.sum_univ_two]
    exact add_comm ..

end Bertrand325
