module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Classification

/-! Polynomial reduction modulo exact differentials for the short elliptic equation. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Module Filter Topology
open UpperHalfPlane PeriodPair

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

namespace Coinvariants

variable {k R : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
variable (d : Derivation k R R) (u v : k) (x y : R)

/-- Normalization: x′=y, y′=6x²+u. -/
structure Laws : Prop where
  cubic : y ^ 2 = 4 * x ^ 3 + 2 * algebraMap k R u * x + algebraMap k R v
  dx : d x = y
  dy : d y = 6 * x ^ 2 + algebraMap k R u

variable {d u v x y} (h : Laws d u v x y)
include h

lemma span (W : Submodule k R) (h₁ : (1 : R) ∈ W) (hx : x ∈ W) (hd : ∀ z, d z ∈ W)
    {z} (hz : z ∈ Algebra.adjoin k ({x,y} : Set R)) : z ∈ W := by
  have pow (n : ℕ) : x ^ n ∈ W := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
    match n with
    | 0 => simpa
    | 1 => simpa
    | 2 =>
      rw [← W.smul_mem_iff (by norm_num : (6 : k) ≠ 0)]
      convert sub_mem (hd y) (W.smul_mem u h₁) using 1
      rw [h.dy, Algebra.smul_def, Algebra.smul_def,map_ofNat,mul_one,add_sub_cancel_right]
    | n+3 =>
      have ne : (((4 * (n+1) + 6 : ℕ): k)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← W.smul_mem_iff ne]
      convert sub_mem (hd (x^(n+1) * y))
        (add_mem (W.smul_mem ((2*(n+1)+1)*u) (ih (n+1) (by omega)))
          (W.smul_mem ((n+1)*v) (ih n (by omega)))) using 1
      rw [d.leibniz,d.leibniz_pow,h.dx,h.dy]
      simp only [Algebra.smul_def,map_mul,map_add,map_ofNat,map_one,map_natCast,
        Nat.add_sub_cancel]
      push_cast
      linear_combination - ((n:R) + 1) * x^n * h.cubic
  have powY (n : ℕ) : x^n * y ∈ W := by
    rw [← W.smul_mem_iff (Nat.cast_ne_zero (R := k) |>.mpr (Nat.succ_ne_zero n))]
    convert hd (x^(n+1)) using 1
    rw [d.leibniz_pow,h.dx, Nat.add_sub_cancel,Nat.cast_smul_eq_nsmul,smul_eq_mul]

  let P (a : R) := ∀ n : ℕ, a * x ^ n ∈ W ∧ a * x ^ n * y ∈ W
  suffices ∀ a, P a → P (z*a) by
    simpa using (this 1 (fun n => by rw [one_mul]; exact ⟨pow n,powY n⟩) 0).1
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    rintro a ha n
    rcases hg with h'|h'
    · rw [h',show x * a * x^n = a * x^(n+1) by ring]
      exact ha _
    · obtain rfl : g = y := h'
      rw [show g * a * x^n = a * x^n * g by ring]
      refine ⟨(ha _).2,?_⟩
      rw [mul_assoc, ← sq,h.cubic]
      convert add_mem (add_mem (W.smul_mem (4 : k) (ha (n+3)).1)
        (W.smul_mem (2*u) (ha (n+1)).1)) (W.smul_mem v (ha n).1) using 1
      simp only [Algebra.smul_def,map_mul,map_ofNat]; ring
  | algebraMap r =>
    intro a ha n
    rw [← Algebra.smul_def,smul_mul_assoc,smul_mul_assoc]
    exact ⟨W.smul_mem r (ha n).1,W.smul_mem r (ha n).2⟩
  | add _ _ _ _ i j =>
    intro a ha n
    specialize i a ha n
    specialize j a ha n
    rw [add_mul,add_mul,add_mul]
    exact ⟨add_mem i.1 j.1,add_mem i.2 j.2⟩
  | mul _ _ _ _ i j =>
    intro a ha
    rw [mul_assoc]; exact i _ (j a ha)

/-- Reduce the differential z dt modulo exacts. -/
lemma reduce {z} (hz : z ∈ Algebra.adjoin k ({x,y} : Set R)) :
    ∃ (a b : k) (f : R), z = algebraMap k R a - algebraMap k R b * x + d f := by
  have hs : z ∈ (k ∙ (1 : R) ⊔ k ∙ x) ⊔ LinearMap.range d.toLinearMap :=
    span h _
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      (fun _ => Submodule.mem_sup_right (LinearMap.mem_range_self d.toLinearMap _)) hz
  obtain ⟨m,hm,_,⟨f,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨_,ha,_,hb,rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hb
  exact ⟨a,-b,f,by simp [Algebra.smul_def]⟩

end Coinvariants

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
