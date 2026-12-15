module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Propagate
public import OAI.NumberTheory.Transcendence.Geo.Affine.Suspension

/-! The suspension subquotient over the field of definition, using a specified complex embedding. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Cell Groups PairVertex Set

/-- A relative cell embeds as a subquotient in the indicated twist of the
ordinary cohomology of a suspension, over any field with a complex embedding. -/
theorem SuspensionTransfer.canon_subquotient {K : Type} [Field K] (s : K →+* ℂ)
    [HBFinite] [KunB] (h : SuspensionTransfer)
    {X D W : SchFT K} (f : W ⟶ X) [IsClosedImmersion f.hom]
    {d : D ⟶ X} [IsClosedImmersion d.hom] (S : Suspension d) (i t : ℤ)
    (e : range f.hom = range d.hom)
    {m : Type} [DecidableEq m] [Fintype m] (b : (single S.space).BBasis s (i + 1) m) :
    ((PairVertex.of f i t).canon s).Subquotient
      (((single S.space).gsys s (i + 1) b).tateTwist (GSys.tate s) (t + 1)) := by
  letI := s.charZero
  let Z := ((single S.space).gsys s (i + 1) b).tateTwist (GSys.tate s) (t + 1)
  change ((PairVertex.of f i t).canon s).Subquotient Z
  apply h (canon_propagates s (fun {_} _ _ V => V.Subquotient Z)
    (fun h₁ h₂ => h₂.trans h₁)) d S ∅ f i t isClosed_empty (by rw [union_empty, e])
  intro R r _ hr
  have : IsEmpty R.X := ⟨fun x => (show r.hom x ∈ S.q.hom ⁻¹' ∅ from
    by rw [← hr]; exact mem_range_self _)⟩
  exact (PairVertex.of r (i + 1) (t + 1)).canon_empty s b

end OAI.NumberTheory.Transcendence.TopAffine

#print axioms OAI.NumberTheory.Transcendence.TopAffine.SuspensionTransfer.canon_subquotient
