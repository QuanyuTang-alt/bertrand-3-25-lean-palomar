module

public import Bertrand325.WeierstrassBettiWinding
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

variable {S T : Scheme.{0}} {f : S ⟶ T} {Y : SFT S} {X : SFT T}
variable {s : S.pt ℂ} {t : T.pt ℂ}

/-- Cartier specialization transports the basis together with its dual loops. -/
theorem cellLoopEvaluation_of_cart (u : SFT.Cart f Y X) (e : f.pt s = t)
    (b : Basis (Fin 2) ℚ ((Cell.single Y).HB s ℚ 1))
    {p : (SFT.anFunctor s).obj Y} (l : Path p p) (j : Fin 2) :
    let g := (Cell.Along.isCart_singleCart u).pullBEquiv ℚ 1 e
    cellLoopEvaluation X t (l.map (u.an e).continuous) ℚ (b.map g.symm j) =
      cellLoopEvaluation Y s l ℚ (b j) := by
  let d := Cell.Along.singleCart u
  let g := (Cell.Along.isCart_singleCart u).pullBEquiv ℚ 1 e
  let x := (b.map g.symm) j
  have hx : d.pullB ℚ 1 e x = b j := g.apply_symm_apply (b j)
  have h := Cell.Along.singleB_pullB_cart ℚ 1 e u x
  rw [hx] at h
  change loopValue (l.map (u.an e).continuous) (Cell.singleB t ℚ 1 X x) =
    loopValue l (Cell.singleB s ℚ 1 Y (b j))
  rw [h]
  exact (loopValue_pull (u.an e) l (Cell.singleB t ℚ 1 X x)).symm

end Bertrand325
