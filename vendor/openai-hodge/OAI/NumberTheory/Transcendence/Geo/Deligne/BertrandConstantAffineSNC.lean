module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.Geo.Resolution.Dimension
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth

public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] [CharZero K] [Resolution]

/-- Projective SNC compactification of a smooth affine scheme of constant
relative dimension, including the hyperplane which cuts out the boundary. -/
theorem smoothAffine_sncCompactification (U : SchFT K) [IsAffine U.X] [Smooth U.π]
    {d : ℕ} (hd : ∀ x, U.π.rdim x = d) :
    ∃ X : SNC K, X.U = U ∧ (∀ x, X.bar.π.rdim x = d) ∧
      ∃ (ι : Type) (_ : Finite ι) (e : X.bar.X ⟶ PSpace ι) (i : ι),
        IsClosedImmersion (Limits.prod.lift X.bar.π e) ∧
        ∀ x, e x ∈ PSpace.chart i ↔ x ∈ Set.range X.j.hom := by
  obtain ⟨M, hp, hh⟩ := Resolution.compactifyAffine U.π (inferInstance : Smooth U.π)
  have hₛ : IsSFT M.π :=
    { toIsSeparated := IsQuasiProjective.isSeparated _
      toLocallyOfFiniteType := IsQuasiProjective.locallyOfFiniteType _
      toQuasiCompact := IsQuasiProjective.quasiCompact }
  let X : SNC K :=
    { bar := { X := M.Y, π := M.π, sft := hₛ }
      Label := Fin M.n
      D := M.V
      snc := M.snc
      projective := hp
      U := U
      j := ⟨M.j, M.over⟩
      openImm := M.openImm
      range := M.range }
  exact ⟨X, rfl, M.rdim_eq hd, hh⟩

/-- Both the relative affine open and the relative projective SNC model retain
 their dimension after forming a constant family. -/
theorem smoothAffine_sncCompactification_baseChange (U : SchFT K)
    [IsAffine U.X] [Smooth U.π] {d : ℕ} (hd : ∀ x, U.π.rdim x = d)
    {T : Scheme} (u : T ⟶ Sp K) :
    ∃ X : SnPair T, X.U = U.baseChange u ∧
      (∀ x, X.bar.π.rdim x = d) ∧ (∀ x, X.U.π.rdim x = d) := by
  obtain ⟨X, e, hX, -⟩ := smoothAffine_sncCompactification U hd
  refine ⟨X.baseChange u, congrArg (fun Z : SchFT K => Z.baseChange u) e,
    fun x => ((X.bar.cart u).rdim_π x).trans (hX _), ?_⟩
  change ∀ x : (X.U.baseChange u).X, (X.U.baseChange u).π.rdim x = d
  rw [e]
  exact fun x => ((U.cart u).rdim_π x).trans (hd _)

end Bertrand325

#print axioms Bertrand325.smoothAffine_sncCompactification
#print axioms Bertrand325.smoothAffine_sncCompactification_baseChange
