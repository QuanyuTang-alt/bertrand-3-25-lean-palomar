module

public import Bertrand325.MovingEllipticFrame
public import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Matrix OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open scoped UpperHalfPlane

/-- The intersection form in an ordered oriented period basis. -/
def ellipticIntersectionMatrix (R : Type) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -1, 0]

@[simp] theorem ellipticIntersectionMatrix_sq (R : Type) [Ring R] :
    ellipticIntersectionMatrix R * ellipticIntersectionMatrix R = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ellipticIntersectionMatrix, Matrix.mul_fin_two]

/-- In the two frames related by the intersection form, the Tate-twisted
cohomology comparison gives the homology comparison. -/
theorem ellipticComparison_duality (g : GL (Fin 2) ℂ) (hdet : g.val.det = -theta) :
    theta • (glDual g).val =
      ellipticIntersectionMatrix ℂ * g.val * ellipticIntersectionMatrix ℂ := by
  let J := ellipticIntersectionMatrix ℂ
  change theta • (g⁻¹ : GL (Fin 2) ℂ).valᵀ = J * g.val * J
  have he : g.valᵀ * (J * g.val * J) = theta • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.det_fin_two] at hdet
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [J, ellipticIntersectionMatrix, Matrix.one_apply, smul_eq_mul]
    all_goals try ring
    all_goals linear_combination -hdet
  calc
    _ = (g⁻¹ : GL (Fin 2) ℂ).valᵀ * (theta • 1) := by rw [Matrix.mul_smul, mul_one]
    _ = J * g.val * J := by
      rw [← he, ← mul_assoc, ← Matrix.transpose_mul]
      have h : g.val * (g⁻¹ : GL (Fin 2) ℂ).val = 1 :=
        congrArg Units.val (mul_inv_cancel g)
      rw [h, Matrix.transpose_one, one_mul]

theorem movingEllipticComparisonGL_det (s : ℂ) (hs : s ≠ 0) (τ : ℍ) :
    (movingEllipticComparisonGL s hs τ).val.det = -theta := by
  rw [movingEllipticComparisonGL, Units.val_mul, Matrix.det_mul, ellipticComparisonGL_entries]
  change (diagonal (![s, s⁻¹] : Fin 2 → ℂ)).det * _ = _
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_cancel₀ hs, one_mul]
  rw [Matrix.det_fin_two]
  have hleg : (τ : ℂ) * ellipticEtaOne τ - ellipticEtaTwo τ = theta := nome_legendre_relation τ
  change 1 * ellipticEtaTwo τ - (τ : ℂ) * ellipticEtaOne τ = -theta
  linear_combination -hleg

/-- The cohomology Hodge line becomes the annihilator of the period row in
homology under the Betti intersection form. -/
theorem ellipticIntersectionMatrix_hodge (τ : ℂ) :
    (ℂ ∙ (![1, τ] : Fin 2 → ℂ)).map (ellipticIntersectionMatrix ℂ).mulVecLin =
      (ellipticPeriodRow τ).ker := by
  rw [Submodule.map_span, Set.image_singleton]
  have he : (ellipticIntersectionMatrix ℂ).mulVecLin (![1, τ] : Fin 2 → ℂ) = ![τ, -1] := by
    ext i
    fin_cases i <;> simp [ellipticIntersectionMatrix, Matrix.mulVec_fin_two]
  rw [he]
  ext w
  rw [Submodule.mem_span_singleton, LinearMap.mem_ker]
  change (∃ a : ℂ, a • (![τ, -1] : Fin 2 → ℂ) = w) ↔ w 0 + τ * w 1 = 0
  constructor
  · rintro ⟨a, rfl⟩
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  · intro h
    refine ⟨-w 1, ?_⟩
    funext i
    fin_cases i
    · change -w 1 * τ = w 0
      linear_combination -h
    · change -w 1 * (-1) = w 1
      ring

end Bertrand325
