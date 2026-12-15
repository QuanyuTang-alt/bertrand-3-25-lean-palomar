module

public import Bertrand325.PolynomialOpenHall
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public noncomputable section

namespace Bertrand325

open Filter Set Topology

private theorem locallyPathConnected_of_covering {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyPathConnectedSpace Y] {f : X → Y} (h : IsCoveringMap f) :
    LocallyPathConnectedSpace X := by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr ?_
  intro x U hU hxU
  obtain ⟨e,hx,_⟩ := h.isLocalHomeomorph x
  letI : LocallyPathConnectedSpace e.target := e.open_target.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace e.source := e.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  let x' : e.source := ⟨x,hx⟩
  have hW : Subtype.val ⁻¹' U ∈ 𝓝 x' := (hU.preimage continuous_subtype_val).mem_nhds hxU
  obtain ⟨W,⟨hWOpen,hxW,hWPath⟩,hWV⟩ := (isOpen_isPathConnected_basis x').mem_iff.mp hW
  have hx' : x ∈ Subtype.val '' W := ⟨x',hxW,rfl⟩
  have hWu : Subtype.val '' W ⊆ U := image_subset_iff.mpr hWV
  apply Filter.mem_of_superset
    ((e.open_source.isOpenMap_subtype_val W hWOpen).mem_nhds hx')
  exact (hWPath.image continuous_subtype_val).subset_pathComponentIn hx' hWu

/-- The marked polynomial principal open has arbitrarily small path
connected neighborhoods. -/
theorem polynomialOpenHall_locallyPathConnected
    {κ : Type} [Fintype κ] (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (d : MvPolynomial κ E) (hd : d ≠ 0) (x : complexPolynomialOpen d) :
    LocallyPathConnectedSpace (polynomialOpenHall E d hd x).Mark := by
  letI : StronglyLocallyContractibleSpace (complexPolynomialOpen d) :=
    complexPolynomialOpen_locallyContractible d
  letI : LocallyPathConnectedSpace (polynomialOpenHall E d hd x).Pt :=
    (polynomialOpenPointHomeomorph d).symm.locallyPathConnectedSpace
  exact locallyPathConnected_of_covering (polynomialOpenHall_loc_properties E d hd x).1

end Bertrand325
