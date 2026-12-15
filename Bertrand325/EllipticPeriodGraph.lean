module

public import Bertrand325.EllipticPeriodFields
public import Bertrand325.ComparisonIsolation
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial Filter
open scoped Topology

/-- Affine coordinates of a framed short Weierstrass curve, including the
period matrix, its inverse, and the inverse discriminant. -/
inductive EllipticPeriodCoordinate
  | g₂ | g₃ | discriminantInverse
  | period₁ | period₂ | quasiPeriod₁ | quasiPeriod₂
  | inverse₁₁ | inverse₁₂ | inverse₂₁ | inverse₂₂
  deriving DecidableEq

instance : Fintype EllipticPeriodCoordinate where
  elems := {.g₂, .g₃, .discriminantInverse, .period₁, .period₂, .quasiPeriod₁, .quasiPeriod₂,
    .inverse₁₁, .inverse₁₂, .inverse₂₁, .inverse₂₂}
  complete i := by cases i <;> simp

/-- The two period rows are the marked periods and the quasi-periods. -/
def ellipticPeriodCoordinates (P : PeriodPair) : EllipticPeriodCoordinate → ℂ :=
  let η₁ := weierstrassQuasiPeriod P ⟨P.ω₁, P.ω₁_mem_lattice⟩
  let η₂ := weierstrassQuasiPeriod P ⟨P.ω₂, P.ω₂_mem_lattice⟩
  let det := P.ω₁ * η₂ - P.ω₂ * η₁
  fun
    | .g₂ => P.g₂
    | .g₃ => P.g₃
    | .discriminantInverse => (P.g₂ ^ 3 - 27 * P.g₃ ^ 2)⁻¹
    | .period₁ => P.ω₁
    | .period₂ => P.ω₂
    | .quasiPeriod₁ => η₁
    | .quasiPeriod₂ => η₂
    | .inverse₁₁ => η₂ / det
    | .inverse₁₂ => -P.ω₂ / det
    | .inverse₂₁ => -η₁ / det
    | .inverse₂₂ => P.ω₁ / det

/-- The four inverse coordinates in the graph are the entries of the
actual inverse comparison matrix. -/
theorem ellipticPeriodCoordinates_inverse_matrix (P : PeriodPair) (Q : GL (Fin 2) ℂ)
    (h : Q.val = !![P.ω₁, P.ω₂;
      weierstrassQuasiPeriod P ⟨P.ω₁, P.ω₁_mem_lattice⟩,
      weierstrassQuasiPeriod P ⟨P.ω₂, P.ω₂_mem_lattice⟩]) :
    (Q⁻¹).val =
      !![ellipticPeriodCoordinates P .inverse₁₁, ellipticPeriodCoordinates P .inverse₁₂;
        ellipticPeriodCoordinates P .inverse₂₁, ellipticPeriodCoordinates P .inverse₂₂] := by
  change ((↑(Q⁻¹) : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, h,
    Matrix.adjugate_fin_two_of, Ring.inverse_eq_inv, Matrix.det_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ellipticPeriodCoordinates, smul_eq_mul, div_eq_mul_inv, mul_comm]

abbrev EllipticPeriodGraphIndex (ι κ : Type) :=
  Option ι ⊕ (κ × EllipticPeriodCoordinate)

/-- The two coefficient functions and the inverse discriminant of each
elliptic factor are the base coordinates of the affine graph chart. -/
def ellipticGraphBaseIndex {ι κ : Type} :
    κ × Fin 3 → EllipticPeriodGraphIndex ι κ :=
  fun j => Sum.inr (j.1, ![EllipticPeriodCoordinate.g₂, .g₃, .discriminantInverse] j.2)

theorem ellipticGraphBaseIndex_injective {ι κ : Type} :
    Function.Injective (ellipticGraphBaseIndex (ι := ι) (κ := κ)) := by
  intro ⟨i, a⟩ ⟨j, b⟩ h
  have hj := congrArg Prod.fst (Sum.inr.inj h)
  have hab := congrArg Prod.snd (Sum.inr.inj h)
  cases hj
  have he : a = b := by
    fin_cases a <;> fin_cases b <;> first | rfl | cases hab
  exact Prod.ext rfl he

/-- Coordinates in the lattice marking with the constant Tate and Kummer row. -/
def ellipticPeriodGraphPoint {ι κ : Type} (L : ι → ℂ) (P : κ → PeriodPair) :
    EllipticPeriodGraphIndex ι κ → ℂ :=
  Sum.elim (Option.elim' theta L) (fun ic => ellipticPeriodCoordinates (P ic.1) ic.2)

/-- The two rational polynomial equations of the manuscript per marked lattice. -/
def ellipticPeriodEquations {ι κ : Type} [Fintype ι] (coeff : κ → Option ι → ℚ) :
    κ × Bool → MvPolynomial (EllipticPeriodGraphIndex ι κ) ℚ
  | (i, false) => X (Sum.inr (i, .period₁)) - 1
  | (i, true) =>
      X (Sum.inl none) * X (Sum.inr (i, .period₂)) -
        ∑ j, C (coeff i j) * X (Sum.inl j)

private theorem periodPair_eq_of_periods {P Q : PeriodPair}
    (h₁ : P.ω₁ = Q.ω₁) (h₂ : P.ω₂ = Q.ω₂) : P = Q := by
  cases P
  cases Q
  cases h₁
  cases h₂
  rfl

/-- The equations determine the ordered period basis, so they determine
the lattice and every coordinate of its frame. -/
theorem ellipticPeriodGraphPoint_eq_of_equations {ι κ : Type} [Fintype ι]
    (L : ι → ℂ) (τ : κ → UpperHalfPlane) (coeff : κ → Option ι → ℚ)
    (hcoeff : ∀ i, ∑ j, (coeff i j : ℂ) * Option.elim' theta L j = theta * (τ i : ℂ))
    (P : κ → PeriodPair) :
    (∀ e, aeval (ellipticPeriodGraphPoint L P) (ellipticPeriodEquations coeff e) = 0) ↔
      P = fun i => nomePeriodPair (τ i) := by
  constructor
  · intro he
    funext i
    apply periodPair_eq_of_periods
    · simpa [ellipticPeriodEquations, ellipticPeriodGraphPoint, ellipticPeriodCoordinates,
        nomePeriodPair, sub_eq_zero] using he (i, false)
    · have h := he (i, true)
      simp only [ellipticPeriodEquations, map_sub, map_mul, map_sum, aeval_X, aeval_C,
        ellipticPeriodGraphPoint, Sum.elim_inl, Sum.elim_inr,
        ellipticPeriodCoordinates, Option.elim'_none, sub_eq_zero] at h
      change theta * (P i).ω₂ = ∑ j, (coeff i j : ℂ) * Option.elim' theta L j at h
      rw [hcoeff] at h
      exact (mul_left_cancel₀ theta_ne_zero h : (P i).ω₂ = (τ i : ℂ))
  · rintro rfl ⟨i, b⟩
    cases b
    · simp [ellipticPeriodEquations, ellipticPeriodGraphPoint, ellipticPeriodCoordinates,
        nomePeriodPair]
    · simp only [ellipticPeriodEquations, map_sub, map_mul, map_sum, aeval_X, aeval_C]
      change theta * (τ i : ℂ) - (∑ j, (coeff i j : ℂ) * Option.elim' theta L j) = 0
      rw [hcoeff, sub_self]

/-- The equations isolate the point on the analytic graph of marked lattices. -/
theorem ellipticPeriodGraphPoint_isolated {ι κ : Type} [Fintype ι]
    (L : ι → ℂ) (τ : κ → UpperHalfPlane) (coeff : κ → Option ι → ℚ)
    (hcoeff : ∀ i, ∑ j, (coeff i j : ℂ) * Option.elim' theta L j = theta * (τ i : ℂ)) :
    let p := ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i))
    (∀ e, aeval p (ellipticPeriodEquations coeff e) = 0) ∧
    ∀ᶠ x in 𝓝 p, x ∈ Set.range (ellipticPeriodGraphPoint L (κ := κ)) →
      (∀ e, aeval x (ellipticPeriodEquations coeff e) = 0) → x = p := by
  dsimp only
  have h := ellipticPeriodGraphPoint_eq_of_equations L τ coeff hcoeff
  refine ⟨(h _).mpr rfl, Filter.Eventually.of_forall ?_⟩
  rintro _ ⟨P, rfl⟩ he
  rw [(h P).mp he]

/-- The additional entries of a normalized frame lie in the field of the
Tate period, the nome logarithm, the base invariants and one quasi-period. -/
theorem ellipticPeriodCoordinates_mem {K : Subfield ℂ} (τ : UpperHalfPlane)
    (ht : theta ∈ K) (hz : theta * (τ : ℂ) ∈ K)
    (hG : ∀ j, ellipticGeometricTriple τ j ∈ K) :
    ∀ c, ellipticPeriodCoordinates (nomePeriodPair τ) c ∈ K := by
  let P := nomePeriodPair τ
  let η₁ := weierstrassQuasiPeriod P ⟨1, P.ω₁_mem_lattice⟩
  let η₂ := weierstrassQuasiPeriod P ⟨(τ : ℂ), P.ω₂_mem_lattice⟩
  obtain ⟨hτ, hη₁, hη₂⟩ := elliptic_comparison_entries_mem K τ ht hz (hG 2)
  have hg₂ : P.g₂ ∈ K := hG 0
  have hg₃ : P.g₃ ∈ K := hG 1
  have hdet : (1 : ℂ) * η₂ - (τ : ℂ) * η₁ = -theta := by
    have hleg := nome_legendre_relation τ
    change (τ : ℂ) * η₁ - η₂ = theta at hleg
    rw [one_mul]
    linear_combination -hleg
  have hm : (1 : ℂ) * η₂ - (τ : ℂ) * η₁ ∈ K := hdet ▸ K.neg_mem ht
  rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)
  · exact hg₂
  · exact hg₃
  · exact K.inv_mem (K.sub_mem (K.pow_mem hg₂ _) (K.mul_mem (natCast_mem K 27) (K.pow_mem hg₃ _)))
  · exact K.one_mem
  · exact hτ
  · exact hη₁
  · exact hη₂
  · exact K.div_mem hη₂ hm
  · exact K.div_mem (K.neg_mem hτ) hm
  · exact K.div_mem (K.neg_mem hη₁) hm
  · exact K.div_mem K.one_mem hm

/-- The framed analytic period graph generates the same field as the smaller
tuple used in the transcendence-degree count. -/
theorem adjoin_ellipticPeriodGraphPoint_eq {ι κ : Type} [Fintype ι]
    (L : ι → ℂ) (τ : κ → UpperHalfPlane) (coeff : κ → Option ι → ℚ)
    (hcoeff : ∀ i, ∑ j, (coeff i j : ℂ) * Option.elim' theta L j = theta * (τ i : ℂ)) :
    IntermediateField.adjoin ComplexAlgebraicNumbers
        (Set.range (ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i)))) =
      IntermediateField.adjoin ComplexAlgebraicNumbers
        (Set.range (Option.elim' theta (Sum.elim L
          (fun im : κ × Fin 3 => ellipticGeometricTriple (τ im.1) im.2)))) := by
  let p := ellipticPeriodGraphPoint L (fun i => nomePeriodPair (τ i))
  let y := Option.elim' theta (Sum.elim L
    (fun im : κ × Fin 3 => ellipticGeometricTriple (τ im.1) im.2))
  let G := IntermediateField.adjoin ComplexAlgebraicNumbers (Set.range p)
  let H := IntermediateField.adjoin ComplexAlgebraicNumbers (Set.range y)
  change G = H
  have hlog (j : Option ι) : Option.elim' theta L j ∈ H := by
    cases j with
    | none => exact IntermediateField.mem_adjoin_of_mem _ ⟨none, rfl⟩
    | some i => exact IntermediateField.mem_adjoin_of_mem _ ⟨some (Sum.inl i), rfl⟩
  have hgeo (i : κ) (j : Fin 3) : ellipticGeometricTriple (τ i) j ∈ H :=
    IntermediateField.mem_adjoin_of_mem _ ⟨some (Sum.inr (i, j)), rfl⟩
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i | ⟨i, c⟩, rfl⟩
    · exact hlog i
    · have hz : theta * (τ i : ℂ) ∈ H := by
        rw [← hcoeff i]
        exact H.toSubfield.sum_mem fun j _ =>
          H.toSubfield.mul_mem (SubfieldClass.ratCast_mem H.toSubfield _) (hlog j)
      exact ellipticPeriodCoordinates_mem (τ i) (hlog none) hz (hgeo i) c
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨(_ | (i | ⟨i, j⟩)), rfl⟩
    · exact IntermediateField.mem_adjoin_of_mem _ ⟨Sum.inl none, rfl⟩
    · exact IntermediateField.mem_adjoin_of_mem _ ⟨Sum.inl (some i), rfl⟩
    · fin_cases j
      · exact IntermediateField.mem_adjoin_of_mem _ ⟨Sum.inr (i, .g₂), rfl⟩
      · exact IntermediateField.mem_adjoin_of_mem _ ⟨Sum.inr (i, .g₃), rfl⟩
      · exact IntermediateField.mem_adjoin_of_mem _ ⟨Sum.inr (i, .quasiPeriod₁), rfl⟩

end Bertrand325
