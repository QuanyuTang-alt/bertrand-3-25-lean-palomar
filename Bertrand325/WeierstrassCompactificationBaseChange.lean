module

public import Bertrand325.WeierstrassAffineCompactification
public import Bertrand325.WeierstrassBoundaryBaseChange
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.IteratedPeriods
open scoped AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A]

def weierstrassProjectiveCart (a b : R) (c : R →+* A) :
    SFT.Cart (Sp.map c) (weierstrassProjectiveSFT (c a) (c b))
      (weierstrassProjectiveSFT a b) where
  hom := weierstrassProjectiveMap a b c
  pb := (weierstrassProjectiveStructure_baseChange a b c).flip

/-- All boundary intersections commute with coefficient base change,
so the cubical affine compactification compares by an actual Cartesian map. -/
theorem weierstrassAffineCompactification_cart (a b : R) (c : R →+* A)
    (h2 : IsUnit (2 : R)) (hD : IsUnit (4 * a ^ 3 + 27 * b ^ 2))
    (h2' : IsUnit (2 : A)) (hD' : IsUnit (4 * (c a) ^ 3 + 27 * (c b) ^ 2)) :
    let M := weierstrassAffineCompactification a b h2 hD
    let M' := weierstrassAffineCompactification (c a) (c b) h2' hD'
    ∃ d : SFT.CartNat (Sp.map c) M'.cube M.cube,
      d.app Cube.empty = weierstrassProjectiveCart a b c := by
  let M := weierstrassAffineCompactification a b h2 hD
  let M' := weierstrassAffineCompactification (c a) (c b) h2' hD'
  exact AffineCompactification.exists_cartNat_of_ideal_comap_eq M'.isClosedCube M.isClosedCube
    (weierstrassProjectiveCart a b c) (fun _ => weierstrassBoundary_comap_coefficients a b c)

end Bertrand325
