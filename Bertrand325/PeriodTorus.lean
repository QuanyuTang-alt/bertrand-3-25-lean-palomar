module

public import Bertrand325.PeriodLattice
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Topology
namespace Bertrand325

/-- The actual analytic torus with its period lattice. -/
abbrev PeriodTorus (L : PeriodPair) := ℂ ⧸ L.lattice.toAddSubgroup

/-- The lattice quotient map is a genuine covering map. -/
theorem periodTorusCover (L : PeriodPair) :
    IsAddQuotientCoveringMap (QuotientAddGroup.mk : ℂ → PeriodTorus L) L.lattice.toAddSubgroup :=
  L.lattice.toAddSubgroup.isAddQuotientCoveringMap_of_comm
    (show IsDiscrete (L.lattice.toAddSubgroup : Set ℂ) from
      (show IsDiscrete (L.lattice : Set ℂ) from by
        have h := (inferInstance : DiscreteTopology L.lattice)
        exact ⟨h⟩))

/-- The actual fundamental group of the period torus is the lattice, written in
its two integer coordinates. -/
def periodTorusFundamentalGroup (L : PeriodPair) :
    FundamentalGroup (PeriodTorus L) (QuotientAddGroup.mk (0 : ℂ)) ≃* Multiplicative (ℤ × ℤ) :=
  ((periodTorusCover L).fundamentalGroupEquiv
      (x := QuotientAddGroup.mk (0 : ℂ)) ⟨0,rfl⟩).trans
    (MulOpposite.opMulEquiv.symm.trans L.latticeEquivProd.toAddEquiv.toMultiplicative)

/-- The straight lift of a period loop, from zero to the specified lattice point. -/
def torusPeriodLift (L : PeriodPair) (l : L.lattice) : Path (0 : ℂ) (l : ℂ) where
  toFun t := (t.val : ℂ)*l
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The loop in the torus obtained from the specified lattice generator. -/
def torusPeriodLoop (L : PeriodPair) (l : L.lattice) :
    Path (QuotientAddGroup.mk (0 : ℂ) : PeriodTorus L) (QuotientAddGroup.mk (0 : ℂ)) :=
  ((torusPeriodLift L l).map (periodTorusCover L).continuous).cast rfl (by
    exact (QuotientAddGroup.eq_zero_iff _).mpr l.property |>.symm)

/-- The topological winding coordinates of this real period loop are the actual
integer coordinates of the lattice point. -/
theorem torusPeriodLoop_coordinates (L : PeriodPair) (l : L.lattice) :
    (periodTorusFundamentalGroup L (.of (.mk (torusPeriodLoop L l)))).toAdd =
      L.latticeEquivProd l := by
  have he : ((periodTorusCover L).fundamentalGroupEquiv
      (x := QuotientAddGroup.mk (0 : ℂ)) ⟨0,rfl⟩) (.of (.mk (torusPeriodLoop L l))) =
      .op (.ofAdd l) := by
    apply (periodTorusCover L).fundamentalGroupToMulOpposite_apply_mk_eq
      (Γ := (torusPeriodLift L l).toContinuousMap)
    · rfl
    · simp
    · change (torusPeriodLift L l) 1 = (l : ℂ)+0
      simp [torusPeriodLift]
  unfold periodTorusFundamentalGroup
  rw [MulEquiv.trans_apply,he]
  rfl

end Bertrand325
