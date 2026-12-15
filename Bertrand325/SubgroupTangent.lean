module

public import OAI.NumberTheory.Transcendence.Groups.Tangent.Rank

/-!
The definitions here reproduce the ordinary subgroup tangent and its
dimension calculation at the identity from OpenAI's
`OAI.NumberTheory.Transcendence.Groups.Tangent.Subgroup`.
The group-rank theorem is imported from OpenAI's source.

Source: openai/math, Apache-2.0, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Groups

namespace Bertrand325

variable {X : Type} [Preaffine X] [Group X]

/-- The Lie algebra embedded in the tangent space at the identity of the
ambient algebraic group. -/
def ordinarySubgroupTangent (H : Subgroup X) : Submodule ℂ (ZTangent (1 : X)) :=
  (regular_subtype_val.dmapTo (show (1 : H).val = 1 from rfl)).range

theorem finrank_ordinarySubgroupTangent [Affine X] [RegularMul X] {H : Subgroup X}
    (h : ZClosed (H : Set X)) :
    Module.finrank ℂ (ordinarySubgroupTangent H) = zdim (H : Set X) := by
  have := h.affine_subgroup
  rw [ordinarySubgroupTangent, LinearMap.finrank_range_of_inj
    (zInducing_subtype_val.dmapTo_injective _), finrank_tangent_group]
  exact zdim_univ_subtype (s := (H : Set X))

end Bertrand325
