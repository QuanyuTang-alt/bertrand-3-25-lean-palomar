module

public import Bertrand325.EllipticKummerDirectSum

@[expose] public noncomputable section
namespace Bertrand325
open Matrix OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The merged Kummer comparison has the Tate and logarithmic integrals in
its first row and the endpoint periods in the remaining rows. -/
def kummerComputedComparison (L : κ → ℂ) : GL (Option κ) ℂ :=
  kummerAffine (Units.mk0 theta theta_ne_zero) L

/-- Matrix multiplication in the finite path and loop coordinates computes
all rows of the merged integral pairing in its displayed cohomology basis. -/
theorem kummerComputedComparison_mulVec (L : κ → ℂ) (v : Option κ → ℂ) :
    (kummerComputedComparison L).val *ᵥ v =
      Option.elim' (kummerMergedIntegralPairing L (kummerMergedLogClass L) v)
        (fun i ↦ kummerMergedIntegralPairing L (kummerMergedEndpointClass L i) v) := by
  rw [kummerComputedComparison, kummerAffine_mulVec, kummerMergedIntegralPairing_logClass]
  funext i
  cases i with
  | none => rfl
  | some i => exact (kummerMergedIntegralPairing_endpointClass L i v).symm

/-- The first Kummer filtration step maps onto the coordinate hyperplane
where the logarithmic integral vanishes. -/
theorem kummerComputedComparison_hodge_image (L : κ → ℂ) :
    ((kummerComputedMHS L).F 0).map (kummerComputedComparison L).val.mulVecLin =
      (LinearMap.proj (R := ℂ) (φ := fun _ : Option κ ↦ ℂ) none).ker := by
  apply Submodule.ext
  intro v
  constructor
  · rintro ⟨w, hw, rfl⟩
    change ((kummerComputedComparison L).val *ᵥ w) none = 0
    rw [kummerComputedComparison_mulVec, Option.elim'_none, kummerMergedIntegralPairing_logClass]
    exact (kummerComputedMHS_F_zero L w).mp hw
  · intro hv
    obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr (kummerComputedComparison L).isUnit) v
    refine ⟨w, (kummerComputedMHS_F_zero L w).mpr ?_, hw⟩
    have he := congrFun hw none
    rw [kummerComputedComparison_mulVec, Option.elim'_none, kummerMergedIntegralPairing_logClass] at he
    exact he.trans hv

/-- The finite framed system given by the merged Kummer period integrals and
its rational mixed Hodge structure. -/
def kummerComputedSys (L : κ → ℂ) : HSys (Option κ) where
  P := kummerComputedComparison L
  T := (kummerComputedMHS L).action

/-- Compatibility of the merged Kummer matrix with the computed Betti Hodge
structure and with its de Rham filtration over the algebraic numbers. -/
theorem kummerComputedSys_hasMHS (L : κ → ℂ) :
    (kummerComputedSys L).HasMHS id (kummerComputedMHS L) where
  act _ := rfl
  defined p := by
    change DefinedOver qbar (SetLike.coe ((kummerHodgeFiltration L p).map
      (kummerComputedComparison L).val.mulVecLin))
    unfold kummerHodgeFiltration
    split_ifs with hp hp0
    · rw [Submodule.map_top, LinearMap.range_eq_top.mpr
        (Matrix.mulVec_surjective_iff_isUnit.mpr (kummerComputedComparison L).isUnit)]
      intro σ hσ v hv
      trivial
    · subst p
      change DefinedOver qbar (SetLike.coe (((kummerComputedMHS L).F 0).map
        (kummerComputedComparison L).val.mulVecLin))
      rw [kummerComputedComparison_hodge_image]
      intro σ hσ v hv
      change σ (v none) = 0
      change v none = 0 at hv
      rw [hv, map_zero]
    · rw [Submodule.map_bot]
      intro σ hσ v hv
      have he : v = 0 := hv
      subst v
      change (fun i : Option κ ↦ σ 0) = 0
      funext i
      exact map_zero σ

/-- The finite framed direct sum of the computed elliptic and Kummer period
matrices, in the same coordinates as the direct-sum mixed Hodge structure. -/
def ellipticKummerComputedSys : {n : ℕ} →
    (Fin n → UpperHalfPlane) → (κ → ℂ) → HSys (ellipticKummerSumIndex κ n)
  | 0, _, L => kummerComputedSys L
  | _n + 1, τ, L => (ellipticComputedSys (τ 0)).sum (ellipticKummerComputedSys (τ ∘ Fin.succ) L)

/-- The whole computed elliptic and Kummer comparison respects the
filtrations of the finite direct sum. -/
theorem ellipticKummerComputedSys_hasMHS (L : κ → ℂ) :
    ∀ {n : ℕ} (τ : Fin n → UpperHalfPlane),
      (ellipticKummerComputedSys τ L).HasMHS id (ellipticKummerSumMHS τ L)
  | 0, _ => kummerComputedSys_hasMHS L
  | _n + 1, τ => (ellipticComputedSys_hasMHS (τ 0)).sum
      (ellipticKummerComputedSys_hasMHS L (τ ∘ Fin.succ))

/-- The computed framed comparison used for the period matrix includes the
separate Tate comparison, given by the empty Kummer system. -/
def ellipticKummerTateComputedSys {n : ℕ} (τ : Fin n → UpperHalfPlane) (L : κ → ℂ) :
    HSys (ellipticKummerSumIndex κ n ⊕ Option Empty) :=
  (ellipticKummerComputedSys τ L).sum (kummerComputedSys (fun i : Empty ↦ i.elim))

/-- The finite framed system, including the separate Tate summand, has the
actual computed direct-sum mixed Hodge structure. -/
theorem ellipticKummerTateComputedSys_hasMHS {n : ℕ}
    (τ : Fin n → UpperHalfPlane) (L : κ → ℂ) :
    (ellipticKummerTateComputedSys τ L).HasMHS id (ellipticKummerTateMHS τ L) :=
  (ellipticKummerComputedSys_hasMHS L τ).sum (kummerComputedSys_hasMHS (fun i : Empty ↦ i.elim))

/-- The framed comparison has the same Mumford–Tate dimension as the
computed direct-sum mixed Hodge structure. -/
theorem ellipticKummerTateComputedSys_mt_zdim {n : ℕ} (τ : Fin (n + 1) → UpperHalfPlane)
    (L : κ → ℂ) (ht : ∀ i, Transcendental ℚ (τ i : ℂ))
    (hno : ∀ i j, i ≠ j → ∀ a b c d : ℚ, c ≠ 0 ∨ d ≠ 0 →
      (a : ℂ) * (τ i : ℂ) + b ≠ ((c : ℂ) * (τ i : ℂ) + d) * (τ j : ℂ))
    (hL : LinearIndependent ℚ (Option.elim' theta L)) :
    zdim ((ellipticKummerTateComputedSys τ L).mt id :
      Set (GL (ellipticKummerSumIndex κ (n + 1) ⊕ Option Empty) ℂ)) =
      1 + Fintype.card κ + 3 * (n + 1) := by
  rw [(ellipticKummerTateComputedSys_hasMHS τ L).mt_eq]
  exact ellipticKummerTateMHS_mt_zdim τ L ht hno hL

end Bertrand325
