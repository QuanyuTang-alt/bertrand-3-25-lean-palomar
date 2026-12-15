module

public import Bertrand325.EllipticLegendre
public import Bertrand325.EllipticPeriodIntegrals
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325

/-- The real period matrix in the source-sign algebraic H1 basis. -/
def nomeEllipticPeriodMatrix (τ : UpperHalfPlane) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  let L := nomePeriodPair τ
  ((LinearMap.fst ℂ ℂ ℂ).smulRight (1,(τ:ℂ)))+
    ((LinearMap.snd ℂ ℂ ℂ).smulRight
      (weierstrassQuasiPeriod L ⟨1,L.ω₁_mem_lattice⟩,
        weierstrassQuasiPeriod L ⟨(τ:ℂ),L.ω₂_mem_lattice⟩))

/-- The actual matrix is invertible because the actual Legendre relation has
been proved; no determinant or comparison nondegeneracy assumption is used. -/
theorem nomeEllipticPeriodMatrix_bijective (τ : UpperHalfPlane) :
    Function.Bijective (nomeEllipticPeriodMatrix τ) := by
  let L := nomePeriodPair τ
  let η1 := weierstrassQuasiPeriod L ⟨1,L.ω₁_mem_lattice⟩
  let η2 := weierstrassQuasiPeriod L ⟨(τ:ℂ),L.ω₂_mem_lattice⟩
  let N : ℂ × ℂ → ℂ × ℂ := fun v ↦ ((η1*v.2-η2*v.1)/theta,((τ:ℂ)*v.1-v.2)/theta)
  have hleg : (τ:ℂ)*η1-η2 = theta := nome_legendre_relation τ
  have hm (v : ℂ × ℂ) : nomeEllipticPeriodMatrix τ v =
      (v.1+v.2*η1,v.1*(τ:ℂ)+v.2*η2) := by
    simp only [nomeEllipticPeriodMatrix,LinearMap.add_apply,LinearMap.smulRight_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one]
    rfl
  have hl : Function.LeftInverse N (nomeEllipticPeriodMatrix τ) := by
    rintro ⟨c,d⟩
    rw [hm]
    apply Prod.ext
    · change (η1*(c*(τ:ℂ)+d*η2)-η2*(c+d*η1))/theta=c
      apply (div_eq_iff theta_ne_zero).mpr
      rw [← hleg]
      ring
    · change ((τ:ℂ)*(c+d*η1)-(c*(τ:ℂ)+d*η2))/theta=d
      apply (div_eq_iff theta_ne_zero).mpr
      rw [← hleg]
      ring
  have hr : Function.RightInverse N (nomeEllipticPeriodMatrix τ) := by
    rintro ⟨a,b⟩
    rw [hm]
    apply Prod.ext
    · change (η1*b-η2*a)/theta+((τ:ℂ)*a-b)/theta*η1=a
      rw [show (η1*b-η2*a)/theta+((τ:ℂ)*a-b)/theta*η1 = a*((τ:ℂ)*η1-η2)/theta by ring,hleg,
        mul_div_cancel_right₀ _ theta_ne_zero]
    · change (η1*b-η2*a)/theta*(τ:ℂ)+((τ:ℂ)*a-b)/theta*η2=b
      rw [show (η1*b-η2*a)/theta*(τ:ℂ)+((τ:ℂ)*a-b)/theta*η2 = b*((τ:ℂ)*η1-η2)/theta by ring,hleg,
        mul_div_cancel_right₀ _ theta_ne_zero]
  exact ⟨hl.injective,hr.surjective⟩

/-- The real two-period integral map is nondegenerate on the actual Kähler H1. -/
theorem nomeEllipticTwoPeriods_bijective (τ : UpperHalfPlane) :
    Function.Bijective (ellipticTwoPeriods (nomePeriodPair τ)) := by
  let L := nomePeriodPair τ
  let h2 : IsUnit (2:ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
  let hD := nomeEllipticDiscriminantUnit τ
  let B := ellipticKaehlerBasisEquiv ℂ (-L.g₂/4) (-L.g₃/4) h2 hD
  have he : ellipticTwoPeriods L ∘ B = nomeEllipticPeriodMatrix τ := by
    funext v
    rcases v with ⟨c,d⟩
    rw [Function.comp_apply]
    have h := ellipticTwoPeriods_basis L h2 hD c d
    change ellipticTwoPeriods L (ellipticKaehlerBasisMap ℂ (-L.g₂/4) (-L.g₃/4) h2 hD (c,d)) = _
    rw [h]
    simp only [nomeEllipticPeriodMatrix,LinearMap.add_apply,LinearMap.smulRight_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one]
    simp only [L,nomePeriodPair,mul_one]
  have hbij : Function.Bijective (ellipticTwoPeriods L ∘ B) := by
    rw [he]; exact nomeEllipticPeriodMatrix_bijective τ
  constructor
  · intro v w hvw
    have hh : (ellipticTwoPeriods L ∘ B) (B.symm v) = (ellipticTwoPeriods L ∘ B) (B.symm w) := by
      simpa only [Function.comp_apply,B.apply_symm_apply] using hvw
    have h := hbij.1 hh
    exact B.symm.injective h
  · exact hbij.2.of_comp

/-- The genuine analytic integral comparison equivalence on the computed global
Kähler H1, with no claims yet about functorial Betti or étale comparison. -/
def nomeEllipticPeriodEquiv (τ : UpperHalfPlane) :
    EllipticKaehlerH1 ℂ (-(nomePeriodPair τ).g₂/4) (-(nomePeriodPair τ).g₃/4) ≃ₗ[ℂ] ℂ × ℂ :=
  LinearEquiv.ofBijective (ellipticTwoPeriods (nomePeriodPair τ)) (nomeEllipticTwoPeriods_bijective τ)

end Bertrand325
