module

public import Mathlib.Topology.Basic
import Mathlib.Order.Filter.Finite

public section

namespace Bertrand325

open Filter
open scoped Topology

/-- If a point is isolated on a graph by finitely many exact equations, then
any family of graph representatives converging to it and eventually satisfying
those equations is eventually the constant family. The equations are allowed
to be arbitrary functions here: continuity or negligibility belongs to the
proof that the given representatives satisfy the equations, not to isolation. -/
theorem eventually_eq_of_isolated_graph {X Y ι A : Type*} [TopologicalSpace X] [Zero A]
    (G : Set X) (P : ι → X → A) (s : Finset ι) (p : X)
    (hiso : ∀ᶠ x in 𝓝 p, x ∈ G → (∀ i ∈ s, P i x = 0) → x = p)
    {l : Filter Y} {q : Y → X} (hlim : Tendsto q l (𝓝 p))
    (hG : ∀ᶠ j in l, q j ∈ G) (hP : ∀ i ∈ s, ∀ᶠ j in l, P i (q j) = 0) :
    ∀ᶠ j in l, q j = p := by
  have hEq : ∀ᶠ j in l, ∀ i ∈ s, P i (q j) = 0 :=
    (Filter.eventually_all_finset s).mpr hP
  have hNear : ∀ᶠ j in l, q j ∈ G → (∀ i ∈ s, P i (q j) = 0) → q j = p :=
    hlim hiso
  filter_upwards [hNear, hG, hEq] with j hj hjG hjP
  exact hj hjG hjP

end Bertrand325
