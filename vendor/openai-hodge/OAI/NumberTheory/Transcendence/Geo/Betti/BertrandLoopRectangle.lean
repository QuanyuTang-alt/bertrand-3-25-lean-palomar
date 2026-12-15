module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.Analysis.Convex.Contractible

@[expose] public noncomputable section

open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.Betti

variable {Y A : Type} [TopologicalSpace Y] [AddCommGroup A]

/-- The loop at one edge of a continuous rectangle whose other two edges
coincide. The basepoint can vary across the rectangle. -/
def rectangleLoop (F : C(I × I, Y)) (hF : ∀ x, F (x, 0) = F (x, 1)) (x : I) :
    Path (F (x, 0)) (F (x, 0)) :=
  (Path.id.map (F.continuous.comp (continuous_const.prodMk continuous_id))).cast rfl (hF x)

/-- Continuous variation of loops preserves the pairing with a class in the
cohomology of the total space, also for a varying loop basepoint. -/
theorem loopValue_rectangle (F : C(I × I, Y)) (hF : ∀ x, F (x, 0) = F (x, 1))
    (z : cohom A Y 1) :
    loopValue (rectangleLoop F hF 0) z = loopValue (rectangleLoop F hF 1) z := by
  letI : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  let b : Path ((0 : I), (0 : I)) (1, 0) :=
    Path.id.map (continuous_id.prodMk continuous_const)
  let t : Path ((0 : I), (1 : I)) (1, 1) :=
    Path.id.map (continuous_id.prodMk continuous_const)
  let l : Path ((0 : I), (0 : I)) (0, 1) :=
    Path.id.map (continuous_const.prodMk continuous_id)
  let r : Path ((1 : I), (0 : I)) (1, 1) :=
    Path.id.map (continuous_const.prodMk continuous_id)
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj z
  have hbt : pathEval (A := A) (b.map F.continuous) = pathEval (t.map F.continuous) :=
    pathEval_congr fun u => hF u
  have h := pathEval_homotopic (hc.map (pull A F))
    (SimplyConnectedSpace.paths_homotopic (l.trans t) (b.trans r))
  rw [pathEval_pull, pathEval_pull, Path.map_trans, Path.map_trans,
    pathEval_trans hc, pathEval_trans hc, hbt] at h
  rw [loopValue_cl _ hc, loopValue_cl _ hc, rectangleLoop, rectangleLoop,
    pathEval_cast, pathEval_cast]
  change pathEval (l.map F.continuous) c = pathEval (r.map F.continuous) c
  exact add_right_cancel (h.trans (add_comm _ _))

end OAI.NumberTheory.Transcendence.Betti

#print axioms OAI.NumberTheory.Transcendence.Betti.loopValue_rectangle
