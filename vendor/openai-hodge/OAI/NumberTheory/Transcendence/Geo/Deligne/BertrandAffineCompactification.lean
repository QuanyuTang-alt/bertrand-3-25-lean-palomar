module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.BertrandConstantAffineSNC
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCompactification

public noncomputable section

namespace Bertrand325

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.IteratedPeriods

variable {K : Type} [Field K] [CharZero K] [Resolution]

/-- A smooth affine scheme with constant dimension has a compactification in the
path-geometric presentation format. -/
theorem smoothAffine_affineCompactification (U : SchFT K)
    [IsAffine U.X] [Smooth U.π] {d : ℕ} (hd : ∀ x, U.π.rdim x = d) :
    ∃ M : AffineCompactification K, M.U = U ∧ M.d = d := by
  obtain ⟨X, hU, hdim, hplane⟩ := smoothAffine_sncCompactification U hd
  let M : AffineCompactification K :=
    { toSnPair := X
      ft := Fintype.ofFinite _
      d := d
      rdim_eq := hdim
      hyperplane := hplane }
  exact ⟨M, hU, rfl⟩

/-- The comparison library's relative compactification of the constant affine
family preserves the affine open and has a Cartesian cubical cell. -/
theorem smoothAffine_affineCompactification_baseChange (U : SchFT K)
    [IsAffine U.X] [Smooth U.π] {d : ℕ} (hd : ∀ x, U.π.rdim x = d)
    {R : Type} [CommRing R] (u : K →+* R) :
    ∃ M : AffineCompactification K, M.U = U ∧
      (M.baseChange u).U = U.baseChange (Sp.map u) ∧
      (M.baseChange u).d = d ∧ (M.cart u).IsCart := by
  obtain ⟨M, hU, hdim⟩ := smoothAffine_affineCompactification U hd
  exact ⟨M, hU, congrArg (fun V : SchFT K => V.baseChange (Sp.map u)) hU,
    hdim, M.isCart_cart u⟩

end Bertrand325

#print axioms Bertrand325.smoothAffine_affineCompactification
#print axioms Bertrand325.smoothAffine_affineCompactification_baseChange
