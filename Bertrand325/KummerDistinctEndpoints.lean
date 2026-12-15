module

public import Bertrand325.Nomes
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

public noncomputable section

namespace Bertrand325

variable {ι : Type*}

/-- Independence of the logarithmic basis and the positive loop implies
all marked endpoints, including 1, are distinct. -/
theorem kummerEndpointComplex_injective (L : ι → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L)) :
    Function.Injective (Option.elim' 1 (fun i => Complex.exp (L i))) := by
  let v := Option.elim' theta L
  have contra (i j : Option ι) (hi : i ≠ none) (hij : i ≠ j)
      (he : Complex.exp (v i) = Complex.exp (v j)) : False := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    apply hL.notMem_span i
    let A := Submodule.span ℚ (v '' {i}ᶜ)
    have hj : v j ∈ A := Submodule.subset_span ⟨j, by simpa using hij.symm, rfl⟩
    have hn₀ : theta ∈ A := Submodule.subset_span ⟨none, by simpa using hi.symm, rfl⟩
    have hnθ : (n : ℚ) • theta = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      simp [Algebra.smul_def, theta]
    change v i ∈ A
    rw [hn, ← hnθ]
    exact A.add_mem hj (A.smul_mem (n : ℚ) hn₀)
  have e (i : Option ι) : Complex.exp (v i) =
      Option.elim' 1 (fun j => Complex.exp (L j)) i := by
    cases i <;> simp [v, theta, Complex.exp_two_pi_mul_I]
  intro i j h
  by_contra hne
  have hex := (e i).trans (h.trans (e j).symm)
  have hne' : j ≠ i := fun eq => hne eq.symm
  by_cases hi : i = none
  · exact contra j i (hi ▸ hne') hne' hex.symm
  · exact contra i j hi hne hex

/-- The algebraic marking is injective over its coefficient field whenever
its complex embedding supplies an independent logarithmic basis. -/
theorem finiteKummerEndpoints_injective {K : Type*} [Field K]
    (s : K →+* ℂ) (a : ι → Kˣ) (L : ι → ℂ)
    (hL : LinearIndependent ℚ (Option.elim' theta L))
    (hExp : ∀ i, Complex.exp (L i) = s (a i)) :
    Function.Injective (fun i : Option ι => i.elim 1 a) := by
  have hmark (i : Option ι) : s (i.elim 1 a : Kˣ) =
      Option.elim' 1 (fun j => Complex.exp (L j)) i := by
    cases i <;> simp [hExp]
  intro i j e
  apply kummerEndpointComplex_injective L hL
  rw [← hmark, ← hmark]
  exact congrArg (fun r : Kˣ => s (r : K)) e

end Bertrand325

#print axioms Bertrand325.finiteKummerEndpoints_injective
