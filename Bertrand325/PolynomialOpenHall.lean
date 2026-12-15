module

public import Bertrand325.AffinePolynomialOpenTopology
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems
open scoped TensorProduct

variable {E σ : Type} [Field E] [Algebra E ℂ]

def polynomialOpenPointCoordinates (d : MvPolynomial σ E)
    (pt : Sol (algebraMap E ℂ) (AffinePolynomialOpen d)) : σ → ℂ :=
  fun i => pt (algebraMap (MvPolynomial σ E) (AffinePolynomialOpen d) (X i))

private theorem polynomialOpenPointCoordinates_aeval (d : MvPolynomial σ E)
    (pt : Sol (algebraMap E ℂ) (AffinePolynomialOpen d)) :
    aeval (polynomialOpenPointCoordinates d pt) = (Sol.equivAlgHom pt).comp
      (Algebra.algHom E (MvPolynomial σ E) (AffinePolynomialOpen d)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [aeval_X, AlgHom.comp_apply] <;> rfl

theorem polynomialOpenPointCoordinates_mem (d : MvPolynomial σ E)
    (pt : Sol (algebraMap E ℂ) (AffinePolynomialOpen d)) :
    polynomialOpenPointCoordinates d pt ∈ complexPolynomialOpen d := by
  change aeval (polynomialOpenPointCoordinates d pt) d ≠ 0
  rw [polynomialOpenPointCoordinates_aeval]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := AffinePolynomialOpen d) d).map
    pt.toRingHom).ne_zero

/-- The complex affine points of a principal open carry its ordinary
topology in the affine variables. -/
def polynomialOpenPointHomeomorph (d : MvPolynomial σ E) :
    Sol (algebraMap E ℂ) (AffinePolynomialOpen d) ≃ₜ complexPolynomialOpen d where
  toFun pt := ⟨polynomialOpenPointCoordinates d pt, polynomialOpenPointCoordinates_mem d pt⟩
  invFun x := Sol.equivAlgHom.symm (affinePolynomialOpenPoint d x.1 x.2)
  left_inv pt := by
    apply Sol.equivAlgHom.injective
    rw [Equiv.apply_symm_apply]
    apply IsLocalization.algHom_ext (Submonoid.powers d)
    apply MvPolynomial.algHom_ext
    intro i
    change affinePolynomialOpenPoint d (polynomialOpenPointCoordinates d pt)
      (polynomialOpenPointCoordinates_mem d pt) (algebraMap _ _ (X i)) =
        polynomialOpenPointCoordinates d pt i
    exact (affinePolynomialOpenPoint_map d (polynomialOpenPointCoordinates d pt)
      (polynomialOpenPointCoordinates_mem d pt) (X i)).trans (aeval_X _ _)
  right_inv x := by
    apply Subtype.ext
    funext i
    change affinePolynomialOpenPoint d x.1 x.2 (algebraMap _ _ (X i)) = x.1 i
    exact (affinePolynomialOpenPoint_map d x.1 x.2 (X i)).trans (aeval_X _ _)
  continuous_toFun := (continuous_pi fun _ => Sol.continuous_apply _).subtype_mk _
  continuous_invFun := (Sol.continuous_iff _).mpr fun r =>
    affinePolynomialOpenPoint_continuous d r

/-- The actual principal-open algebraic base, over the common number field
and anchored at its given complex point. -/
def polynomialOpenHall (E₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E₀] [Fintype σ]
    (d : MvPolynomial σ E₀) (hd : d ≠ 0) (x : complexPolynomialOpen d) : Hall where
  E := E₀
  A := AffinePolynomialOpen d
  smooth := affinePolynomialOpen_smooth d
  geometric F _ _ := affinePolynomialOpen_geometric d hd F
  a := (polynomialOpenPointHomeomorph d).symm x

theorem polynomialOpenHall_loc_properties (E₀ : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ E₀] [Fintype σ]
    (d : MvPolynomial σ E₀) (hd : d ≠ 0) (x : complexPolynomialOpen d) :
    let H := polynomialOpenHall E₀ d hd x
    IsCoveringMap H.loc ∧ Function.Surjective H.loc ∧ SimplyConnectedSpace H.Mark := by
  let H := polynomialOpenHall E₀ d hd x
  let h := polynomialOpenPointHomeomorph d
  letI : StronglyLocallyContractibleSpace (complexPolynomialOpen d) :=
    complexPolynomialOpen_locallyContractible d
  letI : PathConnectedSpace (complexPolynomialOpen d) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (complexPolynomialOpen_pathConnected d ⟨x.1, x.2⟩)
  letI : StronglyLocallyContractibleSpace H.Pt :=
    h.isOpenEmbedding.stronglyLocallyContractibleSpace
  letI : PathConnectedSpace H.Pt := h.symm.pathConnectedSpace
  exact H.mark_properties

/-- An analytic chart can use the local lift through a specified marking. -/
theorem exists_localHallMarking (H : Hall) (hc : IsCoveringMap H.loc) (z : H.Mark) :
    ∃ U : Set H.Pt, IsOpen U ∧ ∃ hz : H.loc z ∈ U, ∃ lift : U → H.Mark,
      Continuous lift ∧ (∀ w, H.loc (lift w) = w.1) ∧ lift ⟨H.loc z, hz⟩ = z := by
  obtain ⟨e, hz, he⟩ := hc.isLocalHomeomorph z
  have htarget : H.loc z ∈ e.target := by
    rw [show H.loc z = e z from congrFun he z]
    exact e.map_source hz
  refine ⟨e.target, e.open_target, htarget, fun w => e.symm w.1,
    e.continuousOn_symm.domRestrict, ?_, ?_⟩
  · intro w
    rw [show H.loc (e.symm w.1) = e (e.symm w.1) from congrFun he (e.symm w.1)]
    exact e.right_inv w.2
  · change e.symm (H.loc z) = z
    rw [show H.loc z = e z from congrFun he z]
    exact e.left_inv hz

end Bertrand325
