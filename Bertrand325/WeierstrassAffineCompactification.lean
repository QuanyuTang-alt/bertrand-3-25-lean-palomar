module

public import Bertrand325.WeierstrassRdim
public import Bertrand325.WeierstrassSnPair
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCompactification

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.IteratedPeriods
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

/-- The genuine pointed Weierstrass compactification in the comparison
library's affine presentation format. -/
def weierstrassAffineCompactification (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) : AffineCompactification R where
  toSnPair := weierstrassSnPair a b h2 hD
  ft := Fintype.ofFinite _
  d := 1
  rdim_eq := weierstrassProjectiveStructure_rdim a b h2 hD
  hyperplane := by
    let i := (weierstrassProjectiveIdeal a b).subschemeι
    let e : weierstrassProjectiveScheme a b ⟶ PSpace (Fin 3) := i ≫ prod.snd
    have he : prod.lift (weierstrassProjectiveStructure a b) e = i := by
      apply prod.hom_ext <;> simp [weierstrassProjectiveStructure, e, i]
    refine ⟨Fin 3, inferInstance, e, 2, ?_, fun p => ?_⟩
    · change IsClosedImmersion (prod.lift (weierstrassProjectiveStructure a b) e)
      rw [he]
      exact inferInstanceAs (IsClosedImmersion (weierstrassProjectiveIdeal a b).subschemeι)
    · change p ∈ i ⁻¹ᵁ PSpace.relChart (Sp R) (2 : Fin 3) ↔
        p ∈ Set.range (weierstrassAffineChartInclusion a b)
      rw [← weierstrassAffineChartInclusion_range]
      exact Iff.rfl

end Bertrand325
