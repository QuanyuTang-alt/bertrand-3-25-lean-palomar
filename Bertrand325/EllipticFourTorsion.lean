module

public import Bertrand325.EllipticHalving
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace Bertrand325

open WeierstrassCurve.Affine

section FourTorsion

variable {F : Type} [Field F] [DecidableEq F] [NeZero (2 : F)]

/-- The first two labelled root points sum to the third. -/
theorem split_short_root_add {W : WeierstrassCurve.Affine F} {u v w : F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hsum : u + v + w = 0) (huv : u ≠ v)
    (hu : W.Nonsingular u 0) (hv : W.Nonsingular v 0) (hw : W.Nonsingular w 0) :
    Point.some u 0 hu + Point.some v 0 hv = Point.some w 0 hw := by
  rw [Point.add_of_X_ne huv, Point.some.injEq]
  have hslope : W.slope u v 0 0 = 0 := by rw [slope_of_X_ne huv, sub_self, zero_div]
  rw [hslope]
  constructor
  · simp only [addX, h₁, h₂, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, sub_zero]
    linear_combination -hsum
  · simp only [addY, negAddY, negY, h₁, h₃, zero_mul, zero_add, neg_zero, sub_zero]

/-- On the split short cubic the three labelled root points comprise all
nonzero points killed by two. -/
theorem split_short_two_torsion_cases {W : WeierstrassCurve.Affine F} {u v w : F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hsum : u + v + w = 0) (h₄ : W.a₄ = u * v + u * w + v * w)
    (h₆ : W.a₆ = -(u * v * w))
    (hu : W.Nonsingular u 0) (hv : W.Nonsingular v 0) (hw : W.Nonsingular w 0)
    (P : W.Point) (hP : (2 : ℕ) • P = 0) :
    P = 0 ∨ P = Point.some u 0 hu ∨ P = Point.some v 0 hv ∨ P = Point.some w 0 hw := by
  cases P with
  | zero => exact Or.inl rfl
  | some a b hab =>
    have hb : b = 0 := by
      by_contra h
      have hne : b ≠ W.negY a b := by
        rw [show W.negY a b = -b from by simp [negY, h₁, h₃]]
        intro he
        have hz : (2 : F) * b = 0 := by linear_combination he
        exact (mul_ne_zero (NeZero.ne (2 : F)) h) hz
      rw [two_nsmul, Point.add_self_of_Y_ne hne] at hP
      exact Point.some_ne_zero _ hP
    subst b
    have he := (equation_iff _ _).mp hab.1
    simp only [h₁, h₂, h₃, zero_mul, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_add, add_zero] at he
    rw [short_cubic_at_split_roots hsum h₄ h₆] at he
    rcases mul_eq_zero.mp he.symm with hab' | hw'
    · rcases mul_eq_zero.mp hab' with hu' | hv'
      · apply Or.inr ∘ Or.inl
        rw [Point.some.injEq]
        exact ⟨sub_eq_zero.mp hu', rfl⟩
      · apply Or.inr ∘ Or.inr ∘ Or.inl
        rw [Point.some.injEq]
        exact ⟨sub_eq_zero.mp hv', rfl⟩
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      rw [Point.some.injEq]
      exact ⟨sub_eq_zero.mp hw', rfl⟩

/-- Any two halves of two different labelled root points generate exactly the
points killed by four in the genuine elliptic curve group. -/
theorem split_short_halves_generate_four_torsion {W : WeierstrassCurve.Affine F} {u v w : F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hsum : u + v + w = 0) (h₄ : W.a₄ = u * v + u * w + v * w)
    (h₆ : W.a₆ = -(u * v * w)) (huv : u ≠ v)
    (hu : W.Nonsingular u 0) (hv : W.Nonsingular v 0) (hw : W.Nonsingular w 0)
    (P Q : W.Point) (hP : (2 : ℕ) • P = Point.some u 0 hu)
    (hQ : (2 : ℕ) • Q = Point.some v 0 hv) (Z : W.Point) :
    Z ∈ AddSubgroup.closure ({P, Q} : Set W.Point) ↔ (4 : ℕ) • Z = 0 := by
  let H := AddSubgroup.closure ({P, Q} : Set W.Point)
  let U := Point.some u 0 hu
  let V := Point.some v 0 hv
  let T := Point.some w 0 hw
  have hUV : U + V = T := split_short_root_add h₁ h₂ h₃ hsum huv hu hv hw
  have hPm : P ∈ H := AddSubgroup.subset_closure (Set.mem_insert P {Q})
  have hQm : Q ∈ H := AddSubgroup.subset_closure (Set.mem_insert_of_mem P (Set.mem_singleton Q))
  have h2m (A : W.Point) (hA : A ∈ H) : (2 : ℕ) • A ∈ H := by
    rw [two_nsmul]
    exact H.add_mem hA hA
  have hUm : U ∈ H := by
    change Point.some u 0 hu ∈ H
    rw [← hP]
    exact h2m P hPm
  have hVm : V ∈ H := by
    change Point.some v 0 hv ∈ H
    rw [← hQ]
    exact h2m Q hQm
  have hTm : T ∈ H := hUV ▸ H.add_mem hUm hVm
  have hclass (A : W.Point) (hA : (2 : ℕ) • A = 0) :
      A = 0 ∨ A = U ∨ A = V ∨ A = T :=
    split_short_two_torsion_cases h₁ h₂ h₃ hsum h₄ h₆ hu hv hw A hA
  have h4 (A : W.Point) : (2 : ℕ) • ((2 : ℕ) • A) = (4 : ℕ) • A := by
    rw [← mul_nsmul]
  constructor
  · intro hZ
    refine AddSubgroup.closure_induction (p := fun z _ => (4 : ℕ) • z = 0)
      ?_ (nsmul_zero _) ?_ ?_ hZ
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · rw [← h4, hP]
        exact split_short_root_double_eq_zero h₁ h₃ hu
      · obtain rfl := Set.mem_singleton_iff.mp hz
        rw [← h4, hQ]
        exact split_short_root_double_eq_zero h₁ h₃ hv
    · intro x y _ _ hx hy
      rw [nsmul_add, hx, hy, add_zero]
    · intro x _ hx
      rw [← zero_sub x, nsmul_sub, nsmul_zero, hx, sub_self]
  · intro hZ
    have hZ' : (2 : ℕ) • ((2 : ℕ) • Z) = 0 := (h4 Z).trans hZ
    obtain ⟨A, hA, hAZ⟩ : ∃ A ∈ H, (2 : ℕ) • A = (2 : ℕ) • Z := by
      rcases hclass ((2 : ℕ) • Z) hZ' with h | h | h | h
      · exact ⟨0, H.zero_mem, (nsmul_zero _).trans h.symm⟩
      · exact ⟨P, hPm, hP.trans h.symm⟩
      · exact ⟨Q, hQm, hQ.trans h.symm⟩
      · refine ⟨P + Q, H.add_mem hPm hQm, ?_⟩
        rw [nsmul_add, hP, hQ, hUV, h]
    have hsub : (2 : ℕ) • (Z - A) = 0 := by rw [nsmul_sub, hAZ, sub_self]
    have hZAm : Z - A ∈ H := by
      rcases hclass (Z - A) hsub with h | h | h | h
      · exact h.symm ▸ H.zero_mem
      · exact h.symm ▸ hUm
      · exact h.symm ▸ hVm
      · exact h.symm ▸ hTm
    simpa only [sub_add_cancel] using H.add_mem hZAm hA

/-- Three square roots of the root differences suffice to construct and
generate all four-torsion when a square root of minus one is in the base. -/
theorem split_short_explicit_four_torsion_generators {W : WeierstrassCurve.Affine F}
    {u v w r s t i : F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hsum : u + v + w = 0) (h₄ : W.a₄ = u * v + u * w + v * w)
    (h₆ : W.a₆ = -(u * v * w)) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hr : r ^ 2 = u - v) (hs : s ^ 2 = u - w) (ht : t ^ 2 = v - w) (hi : i ^ 2 = -1) :
    ∃ hP : W.Nonsingular (u + r * s) (r * s * (r + s)),
      ∃ hQ : W.Nonsingular (v + (i * r) * t) ((i * r) * t * ((i * r) + t)),
        ∀ Z : W.Point, Z ∈ AddSubgroup.closure
          ({Point.some _ _ hP, Point.some _ _ hQ} : Set W.Point) ↔ (4 : ℕ) • Z = 0 := by
  have hvuw : v + u + w = 0 := by linear_combination hsum
  have hv₄ : W.a₄ = v * u + v * w + u * w := by linear_combination h₄
  have hv₆ : W.a₆ = -(v * u * w) := by linear_combination h₆
  have hwu : w + u + v = 0 := by linear_combination hsum
  have hw₄ : W.a₄ = w * u + w * v + u * v := by linear_combination h₄
  have hw₆ : W.a₆ = -(w * u * v) := by linear_combination h₆
  have hir : (i * r) ^ 2 = v - u := by
    rw [mul_pow, hi, hr]
    ring
  have hu := split_short_root_nonsingular h₁ h₂ h₃ hsum h₄ h₆ huv huw
  have hv := split_short_root_nonsingular h₁ h₂ h₃ hvuw hv₄ hv₆ huv.symm hvw
  have hw := split_short_root_nonsingular h₁ h₂ h₃ hwu hw₄ hw₆ huw.symm hvw.symm
  have hP := split_short_half_nonsingular h₁ h₂ h₃ hsum h₄ h₆ huv huw hvw hr hs
  have hQ := split_short_half_nonsingular h₁ h₂ h₃ hvuw hv₄ hv₆ huv.symm hvw huw hir ht
  exact ⟨hP, hQ, split_short_halves_generate_four_torsion
    h₁ h₂ h₃ hsum h₄ h₆ huv hu hv hw _ _
    (split_short_half_double h₁ h₂ h₃ hsum h₄ h₆ huv huw hvw hr hs)
    (split_short_half_double h₁ h₂ h₃ hvuw hv₄ hv₆ huv.symm hvw huw hir ht)⟩

end FourTorsion

end Bertrand325
