module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Separation.Connected

@[expose] public noncomputable section

namespace Bertrand325

open Topology

/-- Quotient the two real coordinates by their integer periods. -/
def realTorusQuotient : ℝ × ℝ → UnitAddCircle × UnitAddCircle :=
  Prod.map (fun x : ℝ => (x : UnitAddCircle)) (fun x : ℝ => (x : UnitAddCircle))

theorem realTorusQuotient_zero : realTorusQuotient (0, 0) = 0 := rfl

theorem realTorusQuotient_isOpenQuotientMap : IsOpenQuotientMap realTorusQuotient :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk

private theorem addCircle_coe_eq_iff (x y : ℝ) :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ n : ℤ, x - y = (n : ℝ) := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_one, eq_comm]

theorem realTorusQuotient_eq_iff (x y : ℝ × ℝ) :
    realTorusQuotient x = realTorusQuotient y ↔
      ∃ a b : ℤ, x.1 - y.1 = (a : ℝ) ∧ x.2 - y.2 = (b : ℝ) := by
  change ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle)) =
    ((y.1 : UnitAddCircle), (y.2 : UnitAddCircle)) ↔ _
  simp only [Prod.mk.injEq, addCircle_coe_eq_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨⟨a, ha⟩, b, hb⟩

/-- A continuous, fiberwise surjective uniformization over a compact base
with the two integer periods gives a product homeomorphism over the base. -/
theorem exists_realTorus_productHomeomorph {T S X : Type*}
    [TopologicalSpace T] [CompactSpace T] [T2Space T] [TopologicalSpace X] [T2Space X]
    (b : T → S) (p : X → S) (f : T → ℝ × ℝ → X)
    (hf : Continuous (fun u : T × (ℝ × ℝ) => f u.1 u.2))
    (hπ : ∀ t x, p (f t x) = b t)
    (hs : ∀ t u, p u = b t → ∃ x, f t x = u)
    (he : ∀ t x y, f t x = f t y ↔ realTorusQuotient x = realTorusQuotient y) :
    ∃ e : (T × (UnitAddCircle × UnitAddCircle)) ≃ₜ
        {u : T × X // p u.2 = b u.1},
      ∀ t x, (e (t, realTorusQuotient x)).val = (t, f t x) := by
  let q := realTorusQuotient
  have hq : Function.Surjective q := realTorusQuotient_isOpenQuotientMap.surjective
  let g (u : T × (UnitAddCircle × UnitAddCircle)) : {v : T × X // p v.2 = b v.1} :=
    ⟨(u.1, f u.1 (hq u.2).choose), hπ _ _⟩
  have hg (t : T) (x : ℝ × ℝ) :
      (g (t, q x)).val = (t, f t x) := by
    exact Prod.ext rfl ((he t _ _).mpr (hq (q x)).choose_spec)
  have hc : Continuous g := by
    apply (IsOpenQuotientMap.id.prodMap realTorusQuotient_isOpenQuotientMap).continuous_comp_iff.mp
    have hg' : g ∘ Prod.map id q =
        (fun u : T × (ℝ × ℝ) => (⟨(u.1, f u.1 u.2), hπ _ _⟩ :
          {v : T × X // p v.2 = b v.1})) := by
      funext u
      apply Subtype.ext
      exact hg _ _
    rw [hg']
    exact (continuous_fst.prodMk hf).subtype_mk _
  have hi : Function.Injective g := by
    intro u v h
    have ht : u.1 = v.1 := congrArg (fun u : {v : T × X // p v.2 = b v.1} => u.val.1) h
    have heq := congrArg (fun u : {v : T × X // p v.2 = b v.1} => u.val.2) h
    change f u.1 (hq u.2).choose = f v.1 (hq v.2).choose at heq
    rw [← ht] at heq
    exact Prod.ext ht ((hq u.2).choose_spec.symm.trans
      (((he u.1 _ _).mp heq).trans (hq v.2).choose_spec))
  have hj : Function.Surjective g := by
    rintro ⟨⟨t, u⟩, hu⟩
    obtain ⟨x, rfl⟩ := hs t u hu
    exact ⟨(t, q x), Subtype.ext (hg t x)⟩
  exact ⟨(Equiv.ofBijective g ⟨hi, hj⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap, hg⟩

/-- A continuous section into the finite subgroup of n-torsion in the
constant torus has constant labels on a preconnected probe. -/
theorem torusTorsionSection_eq {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (n : ℕ) (hn : 0 < n) (s : C(T, UnitAddCircle × UnitAddCircle))
    (hs : ∀ t, n • s t = 0) (u v : T) : s u = s v := by
  let U : Set UnitAddCircle := {x | n • x = 0}
  have hU : U.Finite := AddCircle.finite_torsion (1 : ℝ) hn
  have hf : (Set.range s).Finite := (hU.prod hU).subset (by
    rintro x ⟨t, rfl⟩
    exact ⟨congrArg Prod.fst (hs t), congrArg Prod.snd (hs t)⟩)
  by_contra hne
  exact (isPreconnected_range s.continuous).infinite_of_nontrivial
    ⟨s u, ⟨u, rfl⟩, s v, ⟨v, rfl⟩, hne⟩ hf

end Bertrand325

