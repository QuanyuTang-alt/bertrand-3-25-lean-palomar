module

public import Bertrand325.ComparisonPrecisionRename
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Vector
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public noncomputable section

namespace Bertrand325

open Matrix
open OAI.NumberTheory.Transcendence.Groups

/-- The linear inclusion of an algebraic tangent vector into the affine
coordinates in which a holomorphic map is written. Each coordinate is the
derivation of the corresponding regular coordinate function. -/
def affineTangentCoordinates {X ι : Type} [Preaffine X] {x : X}
    (embedding : X → (ι → ℂ)) : ZTangent x →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => ZTangent.evalLinear (fun t => embedding t i)

/-- The differential of an analytic function on the algebraic tangent, via the
given embedding. Its application to a holomorphic germ is independent of the
ambient extension once the tangent is that of the smooth germ. -/
def analyticDifferentialOnAffineTangent {X ι V : Type} [Fintype ι] [Preaffine X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {x : X}
    (embedding : X → (ι → ℂ)) (F : (ι → ℂ) → V) : ZTangent x →ₗ[ℂ] V :=
  (fderiv ℂ F (embedding x)).toLinearMap.comp (affineTangentCoordinates embedding)

/-- The discrepancy of the frame from the actual comparison matrix, in the
chosen coordinates. The frame may vary off the comparison graph. -/
def comparisonDiscrepancy {ι β n : Type}
    [Fintype n] [DecidableEq n] (base : β → ι) (frame : n → n → ι)
    (comparison : (β → ℂ) → GL n ℂ) (p : ι → ℂ) : Matrix n n ℂ :=
  (((comparison (p ∘ base))⁻¹ : GL n ℂ) : Matrix n n ℂ) *
    (show Matrix n n ℂ from fun i j => p (frame i j))

/-- At an actual graph point the discrepancy is the identity. Thus its
ordinary differential there is also its logarithmic differential. -/
theorem comparisonDiscrepancy_eq_one {ι β n : Type}
    [Fintype n] [DecidableEq n] (base : β → ι) (frame : n → n → ι)
    (comparison : (β → ℂ) → GL n ℂ) (p : ι → ℂ)
    (h : (fun i j => p (frame i j)) = ((comparison (p ∘ base)) : Matrix n n ℂ)) :
    comparisonDiscrepancy base frame comparison p = 1 := by
  rw [comparisonDiscrepancy, h, ← Units.val_mul, inv_mul_cancel, Units.val_one]

end Bertrand325
