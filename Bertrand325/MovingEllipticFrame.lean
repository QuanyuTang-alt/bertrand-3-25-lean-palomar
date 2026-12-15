module

public import Bertrand325.ScaledEllipticComparison
public import Bertrand325.EllipticComparisonMHS
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open Matrix
open scoped UpperHalfPlane

theorem ellipticComparisonGL_entries (τ : ℍ) :
    (ellipticComparisonGL τ).val =
      !![1, (τ : ℂ); ellipticEtaOne τ, ellipticEtaTwo τ] := by
  ext i j
  have h := congrFun (ellipticComparisonGL_mulVec τ (Pi.single j 1)) i
  rw [mulVec_single_one] at h
  fin_cases i <;> fin_cases j <;> simpa using h

/-- Changing the scale of both lattice generators multiplies the two rows
of the homological comparison by the scale and its inverse. -/
def ellipticComparisonScale (s : ℂ) (hs : s ≠ 0) : GL (Fin 2) ℂ where
  val := diagonal ![s, s⁻¹]
  inv := diagonal ![s⁻¹, s]
  val_inv := by
    rw [diagonal_mul_diagonal, diagonal_eq_one]
    funext i
    fin_cases i <;> simp [hs]
  inv_val := by
    rw [diagonal_mul_diagonal, diagonal_eq_one]
    funext i
    fin_cases i <;> simp [hs]

/-- The invertible period matrix of the actual rescaled marked lattice. -/
def movingEllipticComparisonGL (s : ℂ) (hs : s ≠ 0) (τ : ℍ) : GL (Fin 2) ℂ :=
  ellipticComparisonScale s hs * ellipticComparisonGL τ

theorem movingEllipticComparisonGL_entries (s : ℂ) (hs : s ≠ 0) (τ : ℍ) :
    let P := scaledPeriodPair s hs τ
    (movingEllipticComparisonGL s hs τ).val =
      !![P.ω₁, P.ω₂; weierstrassQuasiPeriod P ⟨P.ω₁, P.ω₁_mem_lattice⟩,
        weierstrassQuasiPeriod P ⟨P.ω₂, P.ω₂_mem_lattice⟩] := by
  dsimp only
  rw [movingEllipticComparisonGL, Units.val_mul, ellipticComparisonGL_entries]
  change diagonal ![s, s⁻¹] * !![1, (τ : ℂ); ellipticEtaOne τ, ellipticEtaTwo τ] = _
  ext i j
  fin_cases i <;> fin_cases j
  · simp [diagonal_mul, scaledPeriodPair]
  · simp [diagonal_mul, scaledPeriodPair]
  · simpa [diagonal_mul, ellipticEtaOne, nomePeriodPair] using (scaledQuasiPeriod_first s hs τ).symm
  · simpa [diagonal_mul, ellipticEtaTwo, nomePeriodPair] using (scaledQuasiPeriod_second s hs τ).symm

end Bertrand325
