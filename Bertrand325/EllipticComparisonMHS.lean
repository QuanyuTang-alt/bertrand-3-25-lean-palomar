module

public import Bertrand325.EllipticMHS
public import Bertrand325.KummerMTDimension
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open Matrix OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups

/-- Actual quasi-period in the source's normalized first lattice direction. -/
def ellipticEtaOne (τ : UpperHalfPlane) : ℂ :=
  weierstrassQuasiPeriod (nomePeriodPair τ) ⟨1,(nomePeriodPair τ).ω₁_mem_lattice⟩

/-- Actual quasi-period in the source's second lattice direction. -/
def ellipticEtaTwo (τ : UpperHalfPlane) : ℂ :=
  weierstrassQuasiPeriod (nomePeriodPair τ) ⟨(τ:ℂ),(nomePeriodPair τ).ω₂_mem_lattice⟩

/-- The inverse of the true source-sign elliptic comparison matrix. -/
def ellipticComparisonInverse (τ : UpperHalfPlane) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![((τ:ℂ)*v 1-ellipticEtaTwo τ*v 0)/theta,
    (ellipticEtaOne τ*v 0-v 1)/theta]
  map_add' v w := by
    funext i
    fin_cases i
    · change ((τ:ℂ)*(v 1+w 1)-ellipticEtaTwo τ*(v 0+w 0))/theta =
        ((τ:ℂ)*v 1-ellipticEtaTwo τ*v 0)/theta+((τ:ℂ)*w 1-ellipticEtaTwo τ*w 0)/theta
      ring
    · change (ellipticEtaOne τ*(v 0+w 0)-(v 1+w 1))/theta =
        (ellipticEtaOne τ*v 0-v 1)/theta+(ellipticEtaOne τ*w 0-w 1)/theta
      ring
  map_smul' c v := by
    funext i
    fin_cases i
    · change ((τ:ℂ)*(c*v 1)-ellipticEtaTwo τ*(c*v 0))/theta=
        c*(((τ:ℂ)*v 1-ellipticEtaTwo τ*v 0)/theta)
      ring
    · change (ellipticEtaOne τ*(c*v 0)-c*v 1)/theta=
        c*((ellipticEtaOne τ*v 0-v 1)/theta)
      ring

/-- The genuine source-sign comparison map on finite Betti coordinates. -/
def ellipticComparisonLinear (τ : UpperHalfPlane) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 0+(τ:ℂ)*v 1,ellipticEtaOne τ*v 0+ellipticEtaTwo τ*v 1]
  map_add' v w := by
    funext i
    fin_cases i
    · change v 0+w 0+(τ:ℂ)*(v 1+w 1)=(v 0+(τ:ℂ)*v 1)+(w 0+(τ:ℂ)*w 1)
      ring
    · change ellipticEtaOne τ*(v 0+w 0)+ellipticEtaTwo τ*(v 1+w 1)=
        (ellipticEtaOne τ*v 0+ellipticEtaTwo τ*v 1)+(ellipticEtaOne τ*w 0+ellipticEtaTwo τ*w 1)
      ring
  map_smul' c v := by
    funext i
    fin_cases i
    · change c*v 0+(τ:ℂ)*(c*v 1)=c*(v 0+(τ:ℂ)*v 1)
      ring
    · change ellipticEtaOne τ*(c*v 0)+ellipticEtaTwo τ*(c*v 1)=
        c*(ellipticEtaOne τ*v 0+ellipticEtaTwo τ*v 1)
      ring

/-- Invertibility is proved from the actual Legendre relation. -/
def ellipticComparisonEquiv (τ : UpperHalfPlane) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toLinearMap := ellipticComparisonLinear τ
  invFun := ellipticComparisonInverse τ
  left_inv v := by
    have hleg : (τ:ℂ)*ellipticEtaOne τ-ellipticEtaTwo τ=theta := nome_legendre_relation τ
    funext i
    fin_cases i
    · change ((τ:ℂ)*(ellipticEtaOne τ*v 0+ellipticEtaTwo τ*v 1)-
        ellipticEtaTwo τ*(v 0+(τ:ℂ)*v 1))/theta=v 0
      apply (div_eq_iff theta_ne_zero).mpr
      rw [← hleg]
      ring
    · change (ellipticEtaOne τ*(v 0+(τ:ℂ)*v 1)-
        (ellipticEtaOne τ*v 0+ellipticEtaTwo τ*v 1))/theta=v 1
      apply (div_eq_iff theta_ne_zero).mpr
      rw [← hleg]
      ring
  right_inv v := by
    have hleg : (τ:ℂ)*ellipticEtaOne τ-ellipticEtaTwo τ=theta := nome_legendre_relation τ
    funext i
    fin_cases i
    · change ((τ:ℂ)*v 1-ellipticEtaTwo τ*v 0)/theta+
        (τ:ℂ)*((ellipticEtaOne τ*v 0-v 1)/theta)=v 0
      rw [← mul_div_assoc,← add_div]
      apply (div_eq_iff theta_ne_zero).mpr
      rw [← hleg]
      ring
    · change ellipticEtaOne τ*(((τ:ℂ)*v 1-ellipticEtaTwo τ*v 0)/theta)+
        ellipticEtaTwo τ*((ellipticEtaOne τ*v 0-v 1)/theta)=v 1
      rw [← mul_div_assoc,← mul_div_assoc,← add_div]
      apply (div_eq_iff theta_ne_zero).mpr
      rw [← hleg]
      ring

/-- The genuine integral comparison as an invertible matrix, not an arbitrary
matrix witness with assumed determinant. -/
def ellipticComparisonGL (τ : UpperHalfPlane) : GL (Fin 2) ℂ :=
  glLinear.symm (ellipticComparisonEquiv τ)

theorem ellipticComparisonGL_mulVec (τ : UpperHalfPlane) (v : Fin 2 → ℂ) :
    (ellipticComparisonGL τ).val *ᵥ v =
      ![v 0+(τ:ℂ)*v 1,ellipticEtaOne τ*v 0+ellipticEtaTwo τ*v 1] :=
  glLinear_symm_mulVec _ _

/-- First-row integration sends the actual homology Hodge line exactly onto
the rational de Rham coordinate line. -/
theorem ellipticComparisonGL_hodge_image (τ : UpperHalfPlane) :
    ((ellipticComputedMHS τ).F 0).map (ellipticComparisonGL τ).val.mulVecLin =
      (LinearMap.proj (R:=ℂ) (φ:=fun _ : Fin 2 ↦ ℂ) 0).ker := by
  apply Submodule.ext
  intro v
  constructor
  · rintro ⟨w,hw,rfl⟩
    change ((ellipticComparisonGL τ).val *ᵥ w) 0=0
    rw [ellipticComparisonGL_mulVec]
    exact (ellipticComputedMHS_F_zero τ w).mp hw
  · intro hv
    let w := (ellipticComparisonEquiv τ).symm v
    have he : (ellipticComparisonGL τ).val *ᵥ w=v := by
      rw [ellipticComparisonGL,glLinear_symm_mulVec]
      exact (ellipticComparisonEquiv τ).apply_symm_apply v
    refine ⟨w,?_,he⟩
    apply (ellipticComputedMHS_F_zero τ w).mpr
    have h0 := congrFun he 0
    rw [ellipticComparisonGL_mulVec] at h0
    exact h0.trans hv

/-- The genuine integral matrix and Hodge action in the upstream framed system.
This records finite comparison data only, not the unproved geometric presentation. -/
def ellipticComputedSys (τ : UpperHalfPlane) : HSys (Fin 2) where
  P := ellipticComparisonGL τ
  T := (ellipticComputedMHS τ).action

/-- The actual comparison matrix satisfies the full upstream HasMHS condition,
including rational-algebraic de Rham filtration, with no compatibility hypothesis. -/
theorem ellipticComputedSys_hasMHS (τ : UpperHalfPlane) :
    (ellipticComputedSys τ).HasMHS id (ellipticComputedMHS τ) where
  act t := rfl
  defined p := by
    change DefinedOver qbar (SetLike.coe (((ellipticComputedMHS τ).F p).map
      (ellipticComparisonGL τ).val.mulVecLin))
    change DefinedOver qbar (SetLike.coe ((ellipticHomologyHodge (τ:ℂ) p).map
      (ellipticComparisonGL τ).val.mulVecLin))
    unfold ellipticHomologyHodge
    split_ifs with h h0
    · rw [Submodule.map_top,LinearMap.range_eq_top.mpr
        ((Matrix.mulVec_surjective_iff_isUnit).mpr (ellipticComparisonGL τ).isUnit)]
      intro σ hσ v hv
      trivial
    · subst p
      change DefinedOver qbar (SetLike.coe (((ellipticComputedMHS τ).F 0).map
        (ellipticComparisonGL τ).val.mulVecLin))
      rw [ellipticComparisonGL_hodge_image]
      intro σ hσ v hv
      change σ (v 0)=0
      change v 0=0 at hv
      rw [hv,map_zero]
    · rw [Submodule.map_bot]
      intro σ hσ v hv
      have hz : v=0 := hv
      subst v
      change (fun i : Fin 2 ↦ σ 0)=0
      funext i
      exact map_zero σ

/-- The upstream MT group of this genuine framed system is the actual MHS MT
object; no extra MT equality or dimension input is assumed. -/
theorem ellipticComputedSys_mt (τ : UpperHalfPlane) :
    (ellipticComputedSys τ).mt id=(ellipticComputedMHS τ).mt :=
  (ellipticComputedSys_hasMHS τ).mt_eq

end Bertrand325
