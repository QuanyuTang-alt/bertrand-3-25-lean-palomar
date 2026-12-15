module

public import Bertrand325.WeierstrassProjectiveSNC
public import Bertrand325.WeierstrassBaseChange

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A]

theorem weierstrassPlaneCoordinateIdeal_comap_coefficients
    (c : R →+* A) (i : Fin 3) :
    (weierstrassPlaneCoordinateIdeal R i).comap (prod.map (Sp.map c) (𝟙 (PSpace (Fin 3)))) =
      weierstrassPlaneCoordinateIdeal A i := by
  refine Scheme.IdealSheafData.ext_stalk fun t => ?_
  rw [Scheme.IdealSheafData.stalk_comap, weierstrassPlaneCoordinateIdeal_stalk,
    weierstrassPlaneCoordinateIdeal_stalk, Ideal.map_span, Set.image_singleton]
  refine congrArg (fun r => Ideal.span {r}) ?_
  have h := congrFun (PSpace.poly_map (MvPolynomial.X (R := R) i) c) t
  simpa only [MvPolynomial.map_X, PSpace.poly_X, Scheme.Hom.rawMap_apply] using h.symm

/-- The scheme-theoretic section at infinity commutes with coefficient
base change together with the closed projective model. -/
theorem weierstrassBoundary_comap_coefficients (a b : R) (c : R →+* A) :
    (weierstrassBoundary a b).comap (weierstrassProjectiveMap a b c) =
      weierstrassBoundary (c a) (c b) := by
  unfold weierstrassBoundary
  rw [← Scheme.IdealSheafData.comap_comp, weierstrassProjectiveMap_comp_plane,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_sup,
    weierstrassPlaneCoordinateIdeal_comap_coefficients,
    weierstrassPlaneCoordinateIdeal_comap_coefficients]

end Bertrand325
