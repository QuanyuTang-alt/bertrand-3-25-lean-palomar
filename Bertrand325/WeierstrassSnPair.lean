module

public import Bertrand325.WeierstrassProjectiveSNC
public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

def weierstrassProjectiveSFT (a b : R) : SchFT R where
  X := weierstrassProjectiveScheme a b
  π := weierstrassProjectiveStructure a b
  sft := by
    haveI : IsProjective (weierstrassProjectiveStructure a b) :=
      weierstrassProjectiveStructure_isProjective a b
    haveI : IsProper (weierstrassProjectiveStructure a b) := IsProjective.isProper _
    exact {}

def weierstrassAffineSFT (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) : SchFT R where
  X := Sp (EllipticAffineRing a b)
  π := Sp.map (algebraMap R (EllipticAffineRing a b))
  sft := by
    haveI : Smooth (Sp.map (algebraMap R (EllipticAffineRing a b))) := by
      rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.smooth_algebraMap.mpr (ellipticAffine_smooth h2 hD)
    exact {}

def weierstrassSnPair (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) : SnPair (Sp R) where
  bar := weierstrassProjectiveSFT a b
  Label := Unit
  labelOrder := .ofSubsingleton
  D _ := weierstrassBoundary a b
  snc := weierstrassProjectiveStructure_snc a b h2 hD
  projective := weierstrassProjectiveStructure_isProjective a b
  U := weierstrassAffineSFT a b h2 hD
  j := ⟨weierstrassAffineChartInclusion a b, weierstrassAffineChartInclusion_over a b⟩
  openImm := inferInstanceAs (IsOpenImmersion (weierstrassAffineChartInclusion a b))
  range p := by
    change p ∈ Set.range (weierstrassAffineChartInclusion a b) ↔
      ∀ _ : Unit, p ∉ (weierstrassBoundary a b).support
    rw [forall_const, ← Scheme.Hom.coe_opensRange]
    exact ((not_congr (weierstrassBoundary_mem_support a b p)).trans Classical.not_not).symm

end Bertrand325
