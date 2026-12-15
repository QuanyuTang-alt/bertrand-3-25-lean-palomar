module

public import Bertrand325.EllipticUniformization
public import Bertrand325.EllipticFiber
public import Bertrand325.PeriodTorus
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325

/-- The actual elliptic point map on all of the plane: lattice points map to the
point at infinity, and non-poles to the genuine nonsingular affine point. -/
def nomeEllipticPoint (τ : UpperHalfPlane) (z : ℂ) :
    (periodCubic (nomePeriodPair τ)).toAffine.Point :=
  open scoped Classical in
  if hz : z ∈ (nomePeriodPair τ).lattice then .zero else
    .some ((nomePeriodPair τ).weierstrassP z) ((nomePeriodPair τ).derivWeierstrassP z/2)
      (weierstrass_point_nonsingular τ z hz)

/-- Precisely the true period lattice maps to the point at infinity. -/
theorem nomeEllipticPoint_eq_zero_iff (τ : UpperHalfPlane) (z : ℂ) :
    nomeEllipticPoint τ z = .zero ↔ z ∈ (nomePeriodPair τ).lattice := by
  unfold nomeEllipticPoint
  split_ifs with hz <;> simp [hz]

/-- The full actual point map has exactly the lattice cosets as its fibers. -/
theorem nomeEllipticPoint_eq_iff (τ : UpperHalfPlane) (z w : ℂ) :
    nomeEllipticPoint τ z = nomeEllipticPoint τ w ↔ w-z ∈ (nomePeriodPair τ).lattice := by
  let L := nomePeriodPair τ
  by_cases hz : z ∈ L.lattice
  · rw [show nomeEllipticPoint τ z = .zero from (nomeEllipticPoint_eq_zero_iff τ z).mpr hz,eq_comm,
      nomeEllipticPoint_eq_zero_iff]
    exact ⟨fun hw ↦ sub_mem hw hz,fun hh ↦ by simpa using add_mem hh hz⟩
  · by_cases hw : w ∈ L.lattice
    · rw [show nomeEllipticPoint τ w = .zero from (nomeEllipticPoint_eq_zero_iff τ w).mpr hw,
        nomeEllipticPoint_eq_zero_iff]
      constructor
      · intro hh; exact (hz hh).elim
      · intro hh; exact (hz (by simpa using sub_mem hw hh)).elim
    · have hz' : z ∉ (nomePeriodPair τ).lattice := hz
      have hw' : w ∉ (nomePeriodPair τ).lattice := hw
      have he : nomeEllipticPoint τ z = nomeEllipticPoint τ w ↔
          (L.weierstrassP z,L.derivWeierstrassP z) = (L.weierstrassP w,L.derivWeierstrassP w) := by
        simp only [nomeEllipticPoint,hz',hw',↓reduceDIte,WeierstrassCurve.Affine.Point.some.injEq]
        change (L.weierstrassP z = L.weierstrassP w ∧ L.derivWeierstrassP z/2 = L.derivWeierstrassP w/2) ↔ _
        rw [Prod.mk.injEq]
        constructor
        · rintro ⟨hx,hy⟩
          exact ⟨hx,by linear_combination (2:ℂ)*hy⟩
        · rintro ⟨hx,hy⟩
          exact ⟨hx,congrArg (fun y : ℂ ↦ y/2) hy⟩
      exact he.trans (weierstrass_coordinates_eq_iff_lattice L hz hw)

/-- Descent of the true plane point map to the true analytic torus. -/
def nomeTorusPoint (τ : UpperHalfPlane) : PeriodTorus (nomePeriodPair τ) →
    (periodCubic (nomePeriodPair τ)).toAffine.Point :=
  Quotient.lift (nomeEllipticPoint τ) (by
    intro z w h
    apply (nomeEllipticPoint_eq_iff τ z w).mpr
    have hh := QuotientAddGroup.leftRel_apply.mp h
    change -z+w ∈ (nomePeriodPair τ).lattice at hh
    simpa only [sub_eq_neg_add] using hh)

@[simp] theorem nomeTorusPoint_mk (τ : UpperHalfPlane) (z : ℂ) :
    nomeTorusPoint τ (QuotientAddGroup.mk z) = nomeEllipticPoint τ z := rfl

/-- Global injectivity on the actual analytic torus, not just a local chart. -/
theorem nomeTorusPoint_injective (τ : UpperHalfPlane) : Function.Injective (nomeTorusPoint τ) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ z =>
    induction y using Quotient.inductionOn with
    | _ w =>
      intro h
      apply Quotient.sound
      apply QuotientAddGroup.leftRel_apply.mpr
      have hh := (nomeEllipticPoint_eq_iff τ z w).mp h
      change -z+w ∈ (nomePeriodPair τ).lattice
      simpa only [sub_eq_neg_add] using hh

end Bertrand325
