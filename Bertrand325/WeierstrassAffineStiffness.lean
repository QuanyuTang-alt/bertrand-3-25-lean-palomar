module

public import Bertrand325.WeierstrassSnPair
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometryProof
public import OAI.NumberTheory.Transcendence.Lefschetz.CellProofs

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

/-- Genuine cohomological stiffness of the relative affine elliptic
curve follows from the checked proper smooth model and SNC boundary. -/
theorem weierstrassAffine_stiff (a b : R) (h2 : IsUnit (2 : R))
    (hD : IsUnit (4*a^3+27*b^2)) :
    (Cell.single (weierstrassAffineSFT a b h2 hD)).Stiff (SFT.anOver (Sp R)) (.id _) := by
  letI : Betti.StiffTopology := Betti.StiffTopology.assemblyStep
  letI : Betti.AnalyticMoves := Betti.AnalyticMoves.assemblyStep
  letI : Betti.StiffGeometry := Betti.StiffGeometry.assemblyStep
  let P := weierstrassSnPair a b h2 hD
  letI : IsProjective P.bar.π := P.projective
  letI : IsProper P.bar.π := IsProjective.isProper _
  letI : IsOpenImmersion P.j.hom := P.openImm
  apply Cell.stiff_of_rigid
  intro j
  change ((SFT.anOver (Sp R)).obj P.U).Rigid (.id _)
  exact SFT.rigid_of_sncAt (.id _) P.j (fun p _ => P.snc.sncAt p.support)
    (fun p => ∀ i, ¬ p i) P.range

end Bertrand325
