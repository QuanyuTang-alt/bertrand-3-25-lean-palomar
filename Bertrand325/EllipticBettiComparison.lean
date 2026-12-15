module

public import Bertrand325.EllipticPeriodComparison
public import Bertrand325.EllipticPeriodBetti

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Betti
open OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

namespace Bertrand325

private theorem nomePeriodCycles_span (τ : UpperHalfPlane)
    (b : homology ℤ (nomeProjectiveCurve τ) 1) :
    b = (nomeProjectiveIntegralHomology τ b).1 • nomeFirstPeriodCycle τ +
      (nomeProjectiveIntegralHomology τ b).2 • nomeSecondPeriodCycle τ := by
  apply (nomeProjectiveIntegralHomology τ).injective
  simp only [map_add, map_zsmul, nomeFirstPeriodCycle_coordinates, nomeSecondPeriodCycle_coordinates]
  ext <;> simp

/-- Evaluation of complex singular cohomology on the two actual marked integral cycles. -/
def nomeBettiCycleEvaluation (τ : UpperHalfPlane) : cohom ℂ (nomeProjectiveCurve τ) 1 →ₗ[ℂ] ℂ × ℂ where
  toFun a := let e := (frame (nomeProjectiveCurve τ)).evalH ℤ (add_neg_cancel 1) a
    (e (nomeFirstPeriodCycle τ), e (nomeSecondPeriodCycle τ))
  map_add' a b := by simp
  map_smul' r a := by
    simp only [RingHom.id_apply, Prod.smul_mk]
    apply Prod.ext <;> exact (frame (nomeProjectiveCurve τ)).pairH_smul_left
      (R := ℂ) (AddMonoidHom.smul.flip : ℂ →+ ℤ →+ ℂ) (fun c x n => smul_comm n c x)
      (add_neg_cancel 1) r a _

theorem nomeBettiCycleEvaluation_bijective (τ : UpperHalfPlane) :
    Function.Bijective (nomeBettiCycleEvaluation τ) := by
  let cover : C(ℂ, PeriodTorus (nomePeriodPair τ)) :=
    ⟨QuotientAddGroup.mk, (periodTorusCover (nomePeriodPair τ)).continuous⟩
  let e₀ : C(PeriodTorus (nomePeriodPair τ), nomeProjectiveCurve τ) := nomeTorusProjectiveHomeomorph τ
  let f := e₀.comp cover
  have hf : Function.Surjective f :=
    (nomeTorusProjectiveHomeomorph τ).surjective.comp QuotientAddGroup.mk_surjective
  letI : PathConnectedSpace (nomeProjectiveCurve τ) := hf.pathConnectedSpace f.continuous
  let h : (1 : ℤ) + -1 = 0 := add_neg_cancel 1
  let e := (frame (nomeProjectiveCurve τ)).evalH ℤ (A := ℂ) h
  have he : Function.Bijective e := evalH1_bijective ℤ
  constructor
  · intro a b hab
    have h₁ : e a (nomeFirstPeriodCycle τ) = e b (nomeFirstPeriodCycle τ) := congrArg Prod.fst hab
    have h₂ : e a (nomeSecondPeriodCycle τ) = e b (nomeSecondPeriodCycle τ) := congrArg Prod.snd hab
    apply he.1
    apply LinearMap.ext
    intro c
    have hc := nomePeriodCycles_span τ c
    calc
      e a c = e a ((nomeProjectiveIntegralHomology τ c).1 • nomeFirstPeriodCycle τ +
          (nomeProjectiveIntegralHomology τ c).2 • nomeSecondPeriodCycle τ) := congrArg (e a) hc
      _ = e b ((nomeProjectiveIntegralHomology τ c).1 • nomeFirstPeriodCycle τ +
          (nomeProjectiveIntegralHomology τ c).2 • nomeSecondPeriodCycle τ) := by simp [h₁, h₂]
      _ = e b c := (congrArg (e b) hc).symm
  · rintro ⟨a, b⟩
    let l : homology ℤ (nomeProjectiveCurve τ) 1 →+ ℂ :=
      { toFun := fun c => (nomeProjectiveIntegralHomology τ c).1 • a +
          (nomeProjectiveIntegralHomology τ c).2 • b
        map_zero' := by simp
        map_add' := by
          intros
          simp only [map_add, Prod.fst_add, Prod.snd_add, add_zsmul]
          ac_rfl }
    obtain ⟨w, hw⟩ := he.2 l.toIntLinearMap
    refine ⟨w, ?_⟩
    change (e w (nomeFirstPeriodCycle τ), e w (nomeSecondPeriodCycle τ)) = (a, b)
    simp only [hw]
    change ((nomeProjectiveIntegralHomology τ (nomeFirstPeriodCycle τ)).1 • a +
        (nomeProjectiveIntegralHomology τ (nomeFirstPeriodCycle τ)).2 • b,
      (nomeProjectiveIntegralHomology τ (nomeSecondPeriodCycle τ)).1 • a +
        (nomeProjectiveIntegralHomology τ (nomeSecondPeriodCycle τ)).2 • b) = (a, b)
    simp

/-- Analytic integration identifies the actual affine global Kähler H¹ with
complex singular H¹ of its homogeneous cubic, in the marked-period bases. -/
def nomeEllipticBettiComparison (τ : UpperHalfPlane) :
    NomeKaehlerH1 τ ≃ₗ[ℂ] cohom ℂ (nomeProjectiveCurve τ) 1 :=
  (nomeEllipticPeriodEquiv τ).trans
    (LinearEquiv.ofBijective (nomeBettiCycleEvaluation τ) (nomeBettiCycleEvaluation_bijective τ)).symm

/-- The comparison is characterized by the integrals of the Kähler class
on each of the two marked Betti cycles. -/
theorem nomeEllipticBettiComparison_marked (τ : UpperHalfPlane) (a : NomeKaehlerH1 τ) :
    nomeBettiCycleEvaluation τ (nomeEllipticBettiComparison τ a) =
      (nomeBettiPeriodPairing τ (nomeFirstPeriodCycle τ) a,
        nomeBettiPeriodPairing τ (nomeSecondPeriodCycle τ) a) := by
  rw [nomeBettiPeriodPairing_marked]
  let e := LinearEquiv.ofBijective (nomeBettiCycleEvaluation τ) (nomeBettiCycleEvaluation_bijective τ)
  change e (e.symm (nomeEllipticPeriodEquiv τ a)) = _
  exact e.apply_symm_apply _

/-- Evaluation of the comparison class on any integral singular homology
class equals the linear extension of its two marked path integrals. -/
theorem nomeEllipticBettiComparison_eval (τ : UpperHalfPlane) (a : NomeKaehlerH1 τ)
    (b : homology ℤ (nomeProjectiveCurve τ) 1) :
    (frame (nomeProjectiveCurve τ)).evalH ℤ (add_neg_cancel 1)
      (nomeEllipticBettiComparison τ a) b = nomeBettiPeriodPairing τ b a := by
  let e := (frame (nomeProjectiveCurve τ)).evalH ℤ (add_neg_cancel 1)
    (nomeEllipticBettiComparison τ a)
  have h := nomeEllipticBettiComparison_marked τ a
  have h₁ : e (nomeFirstPeriodCycle τ) = nomeBettiPeriodPairing τ (nomeFirstPeriodCycle τ) a :=
    congrArg Prod.fst h
  have h₂ : e (nomeSecondPeriodCycle τ) = nomeBettiPeriodPairing τ (nomeSecondPeriodCycle τ) a :=
    congrArg Prod.snd h
  change e b = nomeBettiPeriodPairing τ b a
  calc
    e b = e ((nomeProjectiveIntegralHomology τ b).1 • nomeFirstPeriodCycle τ +
        (nomeProjectiveIntegralHomology τ b).2 • nomeSecondPeriodCycle τ) :=
      congrArg e (nomePeriodCycles_span τ b)
    _ = nomeBettiPeriodPairing τ ((nomeProjectiveIntegralHomology τ b).1 • nomeFirstPeriodCycle τ +
        (nomeProjectiveIntegralHomology τ b).2 • nomeSecondPeriodCycle τ) a := by simp [h₁, h₂]
    _ = nomeBettiPeriodPairing τ b a :=
      congrArg (fun x => nomeBettiPeriodPairing τ x a) (nomePeriodCycles_span τ b).symm

end Bertrand325
