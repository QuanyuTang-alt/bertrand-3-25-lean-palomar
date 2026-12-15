module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
public import Mathlib.Topology.NhdsWithin

@[expose] public noncomputable section

open Filter Topology Matrix
open OAI.NumberTheory.Transcendence.Groups

namespace Bertrand325

variable {X n : Type} [TopologicalSpace X] [DecidableEq n] [Fintype n]

/-- A flat vector is generically Hodge on a marked germ when its constant
Betti coordinates are Hodge throughout some neighborhood inside the locus. -/
def GermHodgeVector (M : X → MHS n) (S : Set X) (x : X)
    (e : TensorExpr) (v : e.idx n → ℂ) : Prop :=
  ∀ᶠ y in 𝓝[S] x, ((M y).eval e).IsHodge v

/-- Membership in the ordinary germ specializes a generic Hodge vector to
a Hodge vector in the fiber at the base point. -/
theorem GermHodgeVector.specialize {M : X → MHS n} {S : Set X} {x : X}
    (hx : x ∈ S) {e : TensorExpr} {v : e.idx n → ℂ}
    (hv : GermHodgeVector M S x e v) :
    ((M x).eval e).IsHodge v :=
  hv.self_of_nhdsWithin hx

/-- The subgroup of the ambient general linear group fixing a vector in
the indicated tensor construction. -/
def tensorVectorStabilizer (e : TensorExpr) (v : e.idx n → ℂ) :
    Subgroup (GL n ℂ) :=
  (MulAction.stabilizer (GL (e.idx n) ℂ) v).comap e.eval

theorem tensorVectorStabilizer_zClosed (e : TensorExpr) (v : e.idx n → ℂ) :
    ZClosed (tensorVectorStabilizer e v : Set (GL n ℂ)) :=
  (zClosed_stabilizer_vec v).preimage e.regular_eval

theorem tensorVectorStabilizer_definedOver (e : TensorExpr)
    {v : e.idx n → ℂ} (hv : IsRationalPoint ℚ v) :
    DefinedOver ℚ (tensorVectorStabilizer e v : Set (GL n ℂ)) :=
  hv.definedOver_stabilizer_vec.preimage (e.equivariant_eval ℚ)

/-- The actual Mumford–Tate group fixes every Hodge vector in every tensor
construction on the fiber. -/
theorem mt_le_tensorVectorStabilizer (M : MHS n) (e : TensorExpr)
    {v : e.idx n → ℂ} (hv : (M.eval e).IsHodge v) :
    M.mt ≤ tensorVectorStabilizer e v := by
  apply M.mt_minimal (tensorVectorStabilizer_zClosed e v)
    (tensorVectorStabilizer_definedOver e hv.1)
  intro t
  change (e.eval (M.action t)).val *ᵥ v = v
  rw [← M.eval_action e t]
  exact ((M.eval e).isHodge_iff_action.mp hv).2 t

/-- Pointwise stabilizer of the generic Hodge vectors in the tensor
constructions used in a marked ordinary germ. The full family can be used
by taking `tests = Set.univ`. -/
def germGenericMT (M : X → MHS n) (S : Set X) (x : X) (tests : Set TensorExpr) :
    Subgroup (GL n ℂ) :=
  ⨅ (e : tests) (v : {v : (e.val.idx n) → ℂ // GermHodgeVector M S x e.val v}),
    tensorVectorStabilizer e.val v.val

theorem germGenericMT_zClosed (M : X → MHS n) (S : Set X) (x : X) (tests : Set TensorExpr) :
    ZClosed (germGenericMT M S x tests : Set (GL n ℂ)) := by
  simp only [germGenericMT, Subgroup.coe_iInf]
  exact zClosed_iInter fun e => zClosed_iInter fun v => tensorVectorStabilizer_zClosed e.val v.val

theorem germGenericMT_definedOver (M : X → MHS n) (S : Set X) {x : X} (hx : x ∈ S)
    (tests : Set TensorExpr) :
    DefinedOver ℚ (germGenericMT M S x tests : Set (GL n ℂ)) := by
  simp only [germGenericMT, Subgroup.coe_iInf]
  exact definedOver_iInter fun e => definedOver_iInter fun v =>
    tensorVectorStabilizer_definedOver e.val (v.property.specialize hx).1

/-- Specialization gives the inclusion of the actual fiber group in the
generic stabilizer, in the direction needed by the comparison argument. -/
theorem mt_le_germGenericMT (M : X → MHS n) {S : Set X} {x : X} (hx : x ∈ S)
    (tests : Set TensorExpr) :
    (M x).mt ≤ germGenericMT M S x tests :=
  le_iInf fun e => le_iInf fun v => mt_le_tensorVectorStabilizer _ e.val (v.property.specialize hx)

theorem zdim_mt_le_zdim_germGenericMT (M : X → MHS n) {S : Set X} {x : X} (hx : x ∈ S)
    (tests : Set TensorExpr) :
    zdim ((M x).mt : Set (GL n ℂ)) ≤ zdim (germGenericMT M S x tests : Set (GL n ℂ)) :=
  zdim_mono (mt_le_germGenericMT M hx tests)

/-- The same dimension comparison holds along a scale filter for families
of marked germs whose chosen base points lie in their loci. -/
theorem eventually_zdim_mt_le_zdim_germGenericMT {J : Type}
    (l : Filter J) (M : J → X → MHS n) (S : J → Set X) (x : J → X)
    (tests : Set TensorExpr) (hx : ∀ᶠ j in l, x j ∈ S j) :
    ∀ᶠ j in l, zdim ((M j (x j)).mt : Set (GL n ℂ)) ≤
      zdim (germGenericMT (M j) (S j) (x j) tests : Set (GL n ℂ)) :=
  hx.mono fun j hj => zdim_mt_le_zdim_germGenericMT (M j) hj tests

end Bertrand325
