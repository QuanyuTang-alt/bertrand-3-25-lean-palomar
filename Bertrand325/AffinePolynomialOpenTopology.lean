module

public import Bertrand325.AffinePolynomialOpen
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial

variable {E σ : Type} [Field E] [Algebra E ℂ]

def complexPolynomialOpen (d : MvPolynomial σ E) : Set (σ → ℂ) :=
  {x | aeval x d ≠ 0}

theorem complexPolynomialOpen_isOpen (d : MvPolynomial σ E) :
    IsOpen (complexPolynomialOpen d) := by
  have hc : Continuous (fun x : σ → ℂ => aeval x d) := by
    simpa only [aeval_def, eval_map] using
      (MvPolynomial.continuous_eval (map (algebraMap E ℂ) d))
  exact isOpen_ne_fun hc continuous_const

theorem complexPolynomialOpen_locallyContractible [Fintype σ] (d : MvPolynomial σ E) :
    StronglyLocallyContractibleSpace (complexPolynomialOpen d) := by
  letI : StronglyLocallyContractibleSpace (σ → ℂ) :=
    StronglyLocallyContractibleSpace.of_bases (fun _ => Metric.nhds_basis_ball)
      (fun x _ h => (convex_ball x _).contractibleSpace ⟨x, Metric.mem_ball_self h⟩)
  exact (complexPolynomialOpen_isOpen d).stronglyLocallyContractibleSpace

/-- A nonempty complex principal open is path connected. A line between two
points meets the deleted hypersurface in a finite set of line parameters. -/
theorem complexPolynomialOpen_pathConnected (d : MvPolynomial σ E)
    (hne : (complexPolynomialOpen d).Nonempty) : IsPathConnected (complexPolynomialOpen d) := by
  refine isPathConnected_iff.mpr ⟨hne, ?_⟩
  intro x hx y hy
  let line (t : ℂ) (i : σ) := x i + t * (y i - x i)
  let v (i : σ) : Polynomial ℂ := Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)
  let dC := map (algebraMap E ℂ) d
  let P : Polynomial ℂ := aeval v dC
  have hP (t : ℂ) : P.eval t = aeval (line t) d := by
    have hc : (Polynomial.aeval t).comp (aeval v) = aeval (line t) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [v, line]
    calc
      P.eval t = ((Polynomial.aeval t).comp (aeval v)) dC := by simp [P]
      _ = aeval (line t) d := by
        rw [hc]
        simp only [dC, aeval_def, eval₂_map, RingHom.id_comp]
        rw [show (algebraMap ℂ ℂ) = RingHom.id ℂ from rfl, RingHom.id_comp]
  have hx' : line 0 = x := by funext i; simp [line]
  have hy' : line 1 = y := by funext i; simp [line]
  have h₀ : P.eval 0 ≠ 0 := by rw [hP, hx']; exact hx
  have h₁ : P.eval 1 ≠ 0 := by rw [hP, hy']; exact hy
  have hneP : P ≠ 0 := fun h => h₀ (by simp [h])
  let Z := {t : ℂ | P.IsRoot t}
  have hZ : Z.Countable := (Polynomial.finite_setOfPred_isRoot hneP).countable
  have hc : IsPathConnected Zᶜ := hZ.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have hl : Continuous line := continuous_pi
    (fun _ => continuous_const.add (continuous_id.mul continuous_const))
  have h := (hc.joinedIn 0 h₀ 1 h₁).map hl.continuousOn
  rw [hx', hy'] at h
  refine h.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  change aeval (line t) d ≠ 0
  rwa [← hP]

end Bertrand325
