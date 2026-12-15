module

public import Bertrand325.PolynomialOpenHall

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

/-- The chart of the Hall at a chosen marking can be described on an
ordinary open subset of the ambient complex affine space. -/
theorem exists_polynomialOpenMarkingChart (E : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ E] {σ : Type} [Fintype σ]
    (d : MvPolynomial σ E) (hd : d ≠ 0) (x : complexPolynomialOpen d)
    (z : (polynomialOpenHall E d hd x).Mark) :
    let H := polynomialOpenHall E d hd x
    let x₀ := polynomialOpenPointCoordinates d (H.loc z)
    ∃ V : Set (σ → ℂ), IsOpen V ∧ ∃ h₀ : x₀ ∈ V,
      ∃ m : V → H.Mark, Continuous m ∧ m ⟨x₀, h₀⟩ = z ∧
        ∀ v, polynomialOpenPointCoordinates d (H.loc (m v)) = v.1 := by
  let H := polynomialOpenHall E d hd x
  let e := polynomialOpenPointHomeomorph d
  let g : H.Pt → σ → ℂ := fun v => (e v).1
  have hg : Continuous g := continuous_subtype_val.comp e.continuous
  have ho : IsOpenMap g :=
    (complexPolynomialOpen_isOpen d).isOpenMap_subtype_val.comp e.isOpenMap
  have hinj : Function.Injective g := Subtype.val_injective.comp e.injective
  have hc := (polynomialOpenHall_loc_properties E d hd x).1
  obtain ⟨U, hU, hz, lift, hl, hproj, hbase⟩ := exists_localHallMarking H hc z
  let V := g '' U
  have hv : g (H.loc z) ∈ V := ⟨H.loc z, hz, rfl⟩
  have hmap : Set.MapsTo g U V := fun w hw => ⟨w, hw, rfl⟩
  let G : U → V := hmap.restrict
  have hG : IsOpenMap G := ho.mapsToRestrict hU hmap
  have hgG : Continuous G := hg.restrict hmap
  have bijG : Function.Bijective G := by
    constructor
    · intro a b h
      have h' : g a.1 = g b.1 := congrArg (fun w : V => w.1) h
      exact Subtype.ext (hinj h')
    · rintro ⟨w, v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  let G' := (Equiv.ofBijective G bijG).toHomeomorphOfContinuousOpen hgG hG
  refine ⟨V, ho U hU, hv, lift ∘ G'.symm, hl.comp G'.symm.continuous, ?_, ?_⟩
  · have hg₀ : G' ⟨H.loc z, hz⟩ = ⟨g (H.loc z), hv⟩ := rfl
    change lift (G'.symm ⟨g (H.loc z), hv⟩) = z
    rw [← hg₀, G'.symm_apply_apply]
    exact hbase
  · intro v
    change g (H.loc (lift (G'.symm v))) = v.1
    rw [hproj]
    exact congrArg Subtype.val (G'.apply_symm_apply v)

end Bertrand325
