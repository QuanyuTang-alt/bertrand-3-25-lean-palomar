module

public import Bertrand325.OpenAIComparisonGeometric
public import Bertrand325.EllipticPeriodGraph
public import Bertrand325.FullComparisonField

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial Matrix
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups

local notation "ℚbar" => algebraicClosure ℚ ℂ

variable {ι κ β n : Type}

/-- From the inverse matrices of the cohomological comparison read the
homology period entries in the manuscript's convention. The three regular
coefficient coordinates of each curve are read from the affine base. -/
def cohomologyPeriodReadout
    (base : κ → Fin 3 → β) (ell : κ → Fin 2 → n) (kum : ι → Fin 2 → n) :
    EllipticPeriodGraphIndex ι κ → FullComparisonIndex β (n ⊕ Unit)
  | .inl none => comparisonFrameIndex (.inr ()) (.inr ())
  | .inl (some a) => .inr (.inr (.inl (kum a 1), .inl (kum a 0)))
  | .inr (i, .g₂) => .inl (base i 0)
  | .inr (i, .g₃) => .inl (base i 1)
  | .inr (i, .discriminantInverse) => .inl (base i 2)
  | .inr (i, .period₁) => .inr (.inr (.inl (ell i 0), .inl (ell i 0)))
  | .inr (i, .period₂) => .inr (.inr (.inl (ell i 1), .inl (ell i 0)))
  | .inr (i, .quasiPeriod₁) => .inr (.inr (.inl (ell i 0), .inl (ell i 1)))
  | .inr (i, .quasiPeriod₂) => .inr (.inr (.inl (ell i 1), .inl (ell i 1)))
  | .inr (i, .inverse₁₁) => .inr (.inl (.inl (ell i 0), .inl (ell i 0)))
  | .inr (i, .inverse₁₂) => .inr (.inl (.inl (ell i 1), .inl (ell i 0)))
  | .inr (i, .inverse₂₁) => .inr (.inl (.inl (ell i 0), .inl (ell i 1)))
  | .inr (i, .inverse₂₂) => .inr (.inl (.inl (ell i 1), .inl (ell i 1)))

theorem cohomologyPeriodReadout_eq
    (base : κ → Fin 3 → β) (ell : κ → Fin 2 → n) (kum : ι → Fin 2 → n)
    (p : FullComparisonIndex β (n ⊕ Unit) → ℂ) (L : ι → ℂ) (Q : κ → PeriodPair)
    (hbase : ∀ i j, p (.inl (base i j)) =
      ellipticPeriodGraphPoint L Q (ellipticGraphBaseIndex (i, j)))
    (tate : p (comparisonFrameIndex (.inr ()) (.inr ())) = theta)
    (hL : ∀ a, p (.inr (.inr (.inl (kum a 1), .inl (kum a 0)))) = L a)
    (hmat : ∀ (i : κ), ∃ G : GL (Fin 2) ℂ,
      G.val = !![(Q i).ω₁, (Q i).ω₂;
        weierstrassQuasiPeriod (Q i) ⟨(Q i).ω₁, (Q i).ω₁_mem_lattice⟩,
        weierstrassQuasiPeriod (Q i) ⟨(Q i).ω₂, (Q i).ω₂_mem_lattice⟩] ∧
      (∀ u v, p (.inr (.inr (.inl (ell i v), .inl (ell i u)))) = G.val u v) ∧
      ∀ u v, p (.inr (.inl (.inl (ell i v), .inl (ell i u)))) = (G⁻¹).val u v) :
    comparisonCoordinateProjection (cohomologyPeriodReadout base ell kum) p =
      ellipticPeriodGraphPoint L Q := by
  funext j
  rcases j with a | ⟨i, k⟩
  · cases a with
    | none => exact tate
    | some a => exact hL a
  · obtain ⟨G, hG, hf, hg⟩ := hmat i
    have hi := ellipticPeriodCoordinates_inverse_matrix (Q i) G hG
    cases k
    · exact hbase i 0
    · exact hbase i 1
    · exact hbase i 2
    · exact (hf 0 0).trans (congrFun (congrFun hG 0) 0)
    · exact (hf 0 1).trans (congrFun (congrFun hG 0) 1)
    · exact (hf 1 0).trans (congrFun (congrFun hG 1) 0)
    · exact (hf 1 1).trans (congrFun (congrFun hG 1) 1)
    · exact (hg 0 0).trans (congrFun (congrFun hi 0) 0)
    · exact (hg 0 1).trans (congrFun (congrFun hi 0) 1)
    · exact (hg 1 0).trans (congrFun (congrFun hi 1) 0)
    · exact (hg 1 1).trans (congrFun (congrFun hi 1) 1)

end Bertrand325
