module

public import Bertrand325.WeierstrassBoundaryBaseChange
public import Bertrand325.WeierstrassSnPair
public import OAI.NumberTheory.Transcendence.Geo.Along.Ops

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry

variable {A R : Type} [CommRing A] [CommRing R]

theorem weierstrassAffineChartInclusion_preimage (a b : R) (c : R →+* A) :
    weierstrassProjectiveMap a b c ⁻¹ᵁ (weierstrassAffineChartInclusion a b).opensRange =
      (weierstrassAffineChartInclusion (c a) (c b)).opensRange := by
  ext p
  let q := weierstrassProjectiveMap a b c p
  have hsupport : q ∈ (weierstrassBoundary a b).support ↔
      p ∈ (weierstrassBoundary (c a) (c b)).support := by
    rw [← weierstrassBoundary_comap_coefficients, Scheme.IdealSheafData.support_comap]
    rfl
  change q ∈ (weierstrassAffineChartInclusion a b).opensRange ↔
    p ∈ (weierstrassAffineChartInclusion (c a) (c b)).opensRange
  exact ((not_congr (weierstrassBoundary_mem_support a b q)).trans Classical.not_not).symm.trans
    ((not_congr hsupport).trans
      ((not_congr (weierstrassBoundary_mem_support (c a) (c b) p)).trans Classical.not_not))

theorem weierstrassAffineMap_hasRange (a b : R) (c : R →+* A) :
    Set.range (weierstrassAffineChartInclusion (c a) (c b) ≫ weierstrassProjectiveMap a b c) ⊆
      Set.range (weierstrassAffineChartInclusion a b) := by
  rintro _ ⟨t, rfl⟩
  rw [← Scheme.Hom.coe_opensRange]
  change (weierstrassAffineChartInclusion (c a) (c b)) t ∈
    weierstrassProjectiveMap a b c ⁻¹ᵁ (weierstrassAffineChartInclusion a b).opensRange
  rw [weierstrassAffineChartInclusion_preimage]
  exact Scheme.Hom.mem_opensRange.mpr ⟨t, rfl⟩

/-- The affine chart map induced by change of coefficients, obtained by
restricting the actual projective base-change map. -/
def weierstrassAffineMap (a b : R) (c : R →+* A) :
    Sp (EllipticAffineRing (c a) (c b)) ⟶ Sp (EllipticAffineRing a b) :=
  IsOpenImmersion.lift (weierstrassAffineChartInclusion a b)
    (weierstrassAffineChartInclusion (c a) (c b) ≫ weierstrassProjectiveMap a b c)
    (weierstrassAffineMap_hasRange a b c)

theorem weierstrassAffineStructure_baseChange (a b : R) (c : R →+* A) :
    IsPullback (weierstrassAffineMap a b c)
      (Sp.map (algebraMap A (EllipticAffineRing (c a) (c b))))
      (Sp.map (algebraMap R (EllipticAffineRing a b))) (Sp.map c) := by
  have hs := IsOpenImmersion.isPullback (weierstrassAffineMap a b c)
    (weierstrassAffineChartInclusion (c a) (c b)) (weierstrassAffineChartInclusion a b)
    (weierstrassProjectiveMap a b c)
    (IsOpenImmersion.lift_fac _ _ _).symm (weierstrassAffineChartInclusion_preimage a b c)
  simpa only [weierstrassAffineChartInclusion_over] using
    hs.paste_vert (weierstrassProjectiveStructure_baseChange a b c).flip

/-- Coefficient base change on the actual single affine cohomology cell. -/
def weierstrassAffineCart (a b : R) (c : R →+* A)
    (h2 : IsUnit (2 : R)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2))
    (h2' : IsUnit (2 : A)) (hD' : IsUnit (4 * (c a) ^ 3 + 27 * (c b) ^ 2)) :
    SFT.Cart (Sp.map c) (weierstrassAffineSFT (c a) (c b) h2' hD')
      (weierstrassAffineSFT a b h2 hD) :=
  ⟨weierstrassAffineMap a b c, weierstrassAffineStructure_baseChange a b c⟩

theorem weierstrassAffineCell_isCart (a b : R) (c : R →+* A)
    (h2 : IsUnit (2 : R)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2))
    (h2' : IsUnit (2 : A)) (hD' : IsUnit (4 * (c a) ^ 3 + 27 * (c b) ^ 2)) :
    (Cell.Along.singleCart (weierstrassAffineCart a b c h2 hD h2' hD')).IsCart :=
  Cell.Along.isCart_singleCart _

end Bertrand325
