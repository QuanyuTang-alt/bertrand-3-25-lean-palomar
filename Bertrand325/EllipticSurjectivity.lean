module

public import Bertrand325.EllipticTorusPoint
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology
open Filter Set
namespace Bertrand325

/-- Under the negation of surjectivity for a specified value, the inverse
Weierstrass difference extends by zero at genuine lattice poles. This auxiliary
function is used only in the contradiction proof, not as a substitute point map. -/
def weierstrassInverseDifference (L : PeriodPair) (a : ℂ) (z : ℂ) : ℂ :=
  open scoped Classical in
  if z ∈ L.lattice then 0 else (L.weierstrassP z-a)⁻¹

/-- The actual inverse difference is analytic at each non-pole where the value
`a` is omitted. -/
theorem weierstrassInverseDifference_analytic_nonpole (L : PeriodPair) (a : ℂ)
    (h : ∀ z, z ∉ L.lattice → L.weierstrassP z ≠ a) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ (weierstrassInverseDifference L a) z := by
  have ha : AnalyticAt ℂ (fun w ↦ L.weierstrassP w-a) z :=
    (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
  have hi := ha.inv (sub_ne_zero.mpr (h z hz))
  apply hi.congr
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
  have hw' : w ∉ L.lattice := hw
  simp [weierstrassInverseDifference,hw']

/-- At a true lattice pole the inverse difference is analytic and zero: the
Weierstrass principal part is explicitly removed, not assumed removable. -/
theorem weierstrassInverseDifference_analytic_pole (L : PeriodPair) (a : ℂ) {z : ℂ}
    (hz : z ∈ L.lattice) : AnalyticAt ℂ (weierstrassInverseDifference L a) z := by
  let G : ℂ → ℂ := fun w ↦ L.weierstrassPExcept z w-1/z^2-a
  have hG : AnalyticAt ℂ G z := (L.analyticOnNhd_weierstrassPExcept z z (by simp)).sub
    analyticAt_const |>.sub analyticAt_const
  let Q : ℂ → ℂ := fun w ↦ 1+(w-z)^2*G w
  have hQ : AnalyticAt ℂ Q z := analyticAt_const.add (((analyticAt_id.sub analyticAt_const).pow 2).mul hG)
  have hQ0 : Q z ≠ 0 := by simp [Q]
  have hA : AnalyticAt ℂ (fun w ↦ (w-z)^2/Q w) z :=
    ((analyticAt_id.sub analyticAt_const).pow 2).div hQ hQ0
  have hU : ((L.lattice:Set ℂ) \ {z})ᶜ ∈ 𝓝 z := L.compl_lattice_sdiff_singleton_mem_nhds z
  have hN : ∀ᶠ w in 𝓝 z, Q w ≠ 0 := hQ.continuousAt.eventually_ne hQ0
  apply hA.congr
  filter_upwards [hU,hN] with w hw hq
  by_cases hwz : w=z
  · subst w; simp [weierstrassInverseDifference,hz,Q]
  · have hwl : w ∉ L.lattice := by intro hh; exact hw ⟨hh,hwz⟩
    have he := L.weierstrassPExcept_add ⟨z,hz⟩ w
    have hd : w-z ≠ 0 := sub_ne_zero.mpr hwz
    rw [weierstrassInverseDifference,if_neg hwl]
    change (w-z)^2/(1+(w-z)^2*G w) = (L.weierstrassP w-a)⁻¹
    have hb : L.weierstrassP w-a = (1+(w-z)^2*G w)/(w-z)^2 := by
      dsimp [G]
      have he' : L.weierstrassP w = L.weierstrassPExcept z w+1/(w-z)^2-1/z^2 := by
        simpa only [Subtype.coe_mk,add_sub_assoc] using he.symm
      rw [he']
      field_simp [hd]
      ring
    rw [hb,inv_div]

/-- The actual Weierstrass ℘ attains every complex value off the lattice. -/
theorem weierstrassP_surjective_nonpole (L : PeriodPair) (a : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ L.weierstrassP z = a := by
  by_contra hh
  have h : ∀ z, z ∉ L.lattice → L.weierstrassP z ≠ a := by
    intro z hz he
    exact hh ⟨z,hz,he⟩
  let F := weierstrassInverseDifference L a
  have ha : ∀ z, AnalyticAt ℂ F z := by
    intro z
    by_cases hz : z ∈ L.lattice
    · exact weierstrassInverseDifference_analytic_pole L a hz
    · exact weierstrassInverseDifference_analytic_nonpole L a h hz
  have hp : ∀ z w, w ∈ L.lattice → F (z+w)=F z := by
    intro z w hw
    by_cases hz : z ∈ L.lattice
    · have hzw := add_mem hz hw
      simp [F,weierstrassInverseDifference,hz,hzw]
    · have hzw : z+w ∉ L.lattice := by intro hh; exact hz (by simpa using sub_mem hh hw)
      simp only [F,weierstrassInverseDifference,hz,hzw,if_false]
      rw [L.weierstrassP_add_coe z ⟨w,hw⟩]
  have hc := IsZLattice.isCompact_range_of_periodic L.lattice F
    (continuous_iff_continuousAt.mpr (fun z ↦ (ha z).continuousAt)) hp
  have hconst := (show Differentiable ℂ F from fun z ↦ (ha z).differentiableAt).apply_eq_apply_of_bounded hc.isBounded
  let z := L.ω₁/2
  have hz : z ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have he := hconst z 0
  simp only [F,weierstrassInverseDifference,if_neg hz,if_pos (zero_mem L.lattice)] at he
  exact inv_ne_zero (sub_ne_zero.mpr (h z hz)) he

/-- The actual Weierstrass point map is onto every point of the nonsingular
algebraic elliptic curve, including infinity. -/
theorem nomeEllipticPoint_surjective (τ : UpperHalfPlane) :
    Function.Surjective (nomeEllipticPoint τ) := by
  intro p
  cases p with
  | zero => exact ⟨0,(nomeEllipticPoint_eq_zero_iff τ 0).mpr (zero_mem _)⟩
  | some x y hxy =>
    let L := nomePeriodPair τ
    obtain ⟨z,hz,hx⟩ := weierstrassP_surjective_nonpole L x
    have he := L.derivWeierstrassP_sq z hz
    have heq := hxy.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [periodCubic,WeierstrassCurve.toAffine,zero_mul,add_zero] at heq
    rw [hx] at he
    have hs : (L.derivWeierstrassP z/2)^2 = y^2 := by linear_combination (1/4:ℂ)*he-heq
    obtain hy | hy := (sq_eq_sq_iff_eq_or_eq_neg).mp hs
    · refine ⟨z,?_⟩
      have hz' : z ∉ (nomePeriodPair τ).lattice := hz
      simp only [nomeEllipticPoint,hz',↓reduceDIte]
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx,hy⟩
    · have hzn : -z ∉ L.lattice := by intro h; exact hz (by simpa using neg_mem h)
      refine ⟨-z,?_⟩
      have hzn' : -z ∉ (nomePeriodPair τ).lattice := hzn
      simp only [nomeEllipticPoint,hzn',↓reduceDIte]
      congr 1
      · rw [L.weierstrassP_neg]; exact hx
      · rw [L.derivWeierstrassP_neg,neg_div,hy,neg_neg]

/-- The actual point map from the real period torus is a bijection. This is
set-level uniformization; group law and analytic manifold compatibility are separate. -/
theorem nomeTorusPoint_bijective (τ : UpperHalfPlane) : Function.Bijective (nomeTorusPoint τ) := by
  refine ⟨nomeTorusPoint_injective τ,?_⟩
  intro p
  obtain ⟨z,hz⟩ := nomeEllipticPoint_surjective τ p
  exact ⟨QuotientAddGroup.mk z,hz⟩

/-- Set-level uniformization for the actual complex elliptic curve. -/
def nomeTorusPointEquiv (τ : UpperHalfPlane) : PeriodTorus (nomePeriodPair τ) ≃
    (periodCubic (nomePeriodPair τ)).toAffine.Point :=
  Equiv.ofBijective (nomeTorusPoint τ) (nomeTorusPoint_bijective τ)

end Bertrand325
