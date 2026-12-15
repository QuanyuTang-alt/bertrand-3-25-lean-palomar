module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Hurewicz
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Bertrand325.PeriodTorus

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Betti
open OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

namespace Bertrand325

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A] {x : X}

/-- The integral Hurewicz map, with the ordinary fundamental-group convention
for composition. Degree-one homology is commutative, so the chronological
order in the representative paths gives the same addition. -/
def integralHurewicz (x : X) : FundamentalGroup X x →* Multiplicative (homology ℤ X 1) where
  toFun p := Multiplicative.ofAdd (hur ℤ p.toPath)
  map_one' := congrArg Multiplicative.ofAdd (hur_refl ℤ x)
  map_mul' p q := congrArg Multiplicative.ofAdd (by
    change hur ℤ (q.toPath.trans p.toPath) = hur ℤ p.toPath + hur ℤ q.toPath
    exact (hur_trans ℤ q.toPath p.toPath).trans (add_comm ..))

variable [PathConnectedSpace X]

/-- If the fundamental group is abelian, Hurewicz is an equivalence. The
given coordinates witness commutativity and leave the loop map unchanged. -/
def integralHurewiczEquiv (e : FundamentalGroup X x ≃* Multiplicative A) :
    FundamentalGroup X x ≃* Multiplicative (homology ℤ X 1) := by
  refine MulEquiv.ofBijective (integralHurewicz x) ⟨?_, ?_⟩
  · have hc : commutator (FundamentalGroup X x) = ⊥ := by
      apply (commutator_eq_bot_iff _).mpr
      refine IsMulCommutative.of_comm fun p q => e.injective ?_
      exact (map_mul e p q).trans ((mul_comm (e p) (e q)).trans (map_mul e q p).symm)
    apply (injective_iff_map_eq_one _).mpr
    intro p hp
    change hur ℤ p.toPath = 0 at hp
    have hm := (hur_eq_zero_fundamental p).mp hp
    rwa [hc, Subgroup.mem_bot] at hm
  · intro a
    obtain ⟨p, hp⟩ := hur_surjective (x := x) (Multiplicative.toAdd a)
    exact ⟨FundamentalGroup.fromPath p, congrArg Multiplicative.ofAdd hp⟩

/-- Transport a given coordinate system for the abelian fundamental group to
the genuine integral singular first homology by the loop-class map. -/
def integralH1EquivOfFundamentalGroup (e : FundamentalGroup X x ≃* Multiplicative A) :
    homology ℤ X 1 ≃+ A :=
  AddEquiv.toMultiplicative.symm ((integralHurewiczEquiv e).symm.trans e)

/-- The homology coordinates of a loop class are its specified coordinates in
the fundamental group. -/
@[simp] theorem integralH1EquivOfFundamentalGroup_hur
    (e : FundamentalGroup X x ≃* Multiplicative A) (p : FundamentalGroup X x) :
    integralH1EquivOfFundamentalGroup e (hur ℤ p.toPath) = Multiplicative.toAdd (e p) := by
  let h := integralHurewiczEquiv e
  change Multiplicative.toAdd (e (h.symm (h p))) = _
  rw [h.symm_apply_apply]

/-- The marked period torus has integral singular H₁ with the two lattice
generators as its two coordinates. -/
def periodTorusIntegralHomology (L : PeriodPair) :
    homology ℤ (PeriodTorus L) 1 ≃+ (ℤ × ℤ) := by
  letI : PathConnectedSpace (PeriodTorus L) :=
    QuotientAddGroup.mk_surjective.pathConnectedSpace (periodTorusCover L).continuous
  exact integralH1EquivOfFundamentalGroup (periodTorusFundamentalGroup L)

/-- The singular homology class of the specified period loop is the lattice
coordinate of its endpoint in the covering plane. -/
theorem periodTorusIntegralHomology_coordinates (L : PeriodPair) (v : L.lattice) :
    periodTorusIntegralHomology L (hur ℤ (.mk (torusPeriodLoop L v))) = L.latticeEquivProd v := by
  letI : PathConnectedSpace (PeriodTorus L) :=
    QuotientAddGroup.mk_surjective.pathConnectedSpace (periodTorusCover L).continuous
  let p := FundamentalGroup.fromPath (.mk (torusPeriodLoop L v))
  change integralH1EquivOfFundamentalGroup (periodTorusFundamentalGroup L) (hur ℤ p.toPath) = _
  rw [integralH1EquivOfFundamentalGroup_hur]
  exact torusPeriodLoop_coordinates L v

end Bertrand325
