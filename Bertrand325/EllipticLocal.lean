module

public import Bertrand325.EllipticAnalytic
public import Bertrand325.EllipticFiber
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology
namespace Bertrand325

/-- The actual two Weierstrass coordinates of the affine point map. -/
def weierstrassCoordinates (L : PeriodPair) (z : ℂ) : ℂ × ℂ :=
  (L.weierstrassP z,L.derivWeierstrassP z/2)

/-- For the actual nome lattice the two coordinates never have zero derivative
simultaneously, including at branch points. -/
theorem nomeWeierstrassCoordinates_immersion (τ : UpperHalfPlane) {z : ℂ}
    (hz : z ∉ (nomePeriodPair τ).lattice) :
    (nomePeriodPair τ).derivWeierstrassP z ≠ 0 ∨
      deriv (nomePeriodPair τ).derivWeierstrassP z ≠ 0 := by
  let L := nomePeriodPair τ
  by_cases hD : L.derivWeierstrassP z = 0
  · right
    rw [weierstrass_second_deriv L hz]
    intro h2
    have hg2 : L.g₂ = 12*L.weierstrassP z^2 := by linear_combination (-2 : ℂ)*h2
    have he := L.derivWeierstrassP_sq z hz
    rw [hD,hg2] at he
    have hg3 : L.g₃ = -8*L.weierstrassP z^3 := by linear_combination he
    have hdisc := nomePeriodCubic_discriminant_ne_zero τ
    rw [periodCubic_discriminant] at hdisc
    exact hdisc (by change L.g₂^3-27*L.g₃^2=0; rw [hg2,hg3]; ring)
  · exact Or.inl hD

/-- An analytic scalar function with nonzero derivative is injective on a
neighborhood of the point. The inverse function theorem supplies the neighborhood. -/
theorem analytic_locally_injective {f : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) :
    ∃ U ∈ 𝓝 z, Set.InjOn f U := by
  let g := ha.hasStrictDerivAt.localInverse f (deriv f z) z hd
  have h := ha.hasStrictDerivAt.eventually_left_inverse hd
  refine ⟨{w | g (f w) = w},h,?_⟩
  intro u hu v hv he
  exact hu.symm.trans ((congrArg g he).trans hv)

/-- The genuine Weierstrass point map is locally injective at every non-pole.
This does not yet prove a global uniformization isomorphism. -/
theorem nomeWeierstrassCoordinates_locally_injective (τ : UpperHalfPlane) {z : ℂ}
    (hz : z ∉ (nomePeriodPair τ).lattice) :
    ∃ U ∈ 𝓝 z, Set.InjOn (weierstrassCoordinates (nomePeriodPair τ)) U := by
  let L := nomePeriodPair τ
  obtain hP | hD := nomeWeierstrassCoordinates_immersion τ hz
  · have hd : deriv L.weierstrassP z ≠ 0 := by rw [L.deriv_weierstrassP]; exact hP
    obtain ⟨U,hU,hi⟩ := analytic_locally_injective (L.analyticOnNhd_weierstrassP z hz) hd
    exact ⟨U,hU,fun x hx y hy he ↦ hi hx hy (congrArg Prod.fst he)⟩
  · obtain ⟨U,hU,hi⟩ := analytic_locally_injective (L.analyticOnNhd_derivWeierstrassP z hz) hD
    refine ⟨U,hU,fun x hx y hy he ↦ hi hx hy ?_⟩
    have hh := congrArg Prod.snd he
    change L.derivWeierstrassP x / 2 = L.derivWeierstrassP y / 2 at hh
    linear_combination (2 : ℂ)*hh

end Bertrand325
