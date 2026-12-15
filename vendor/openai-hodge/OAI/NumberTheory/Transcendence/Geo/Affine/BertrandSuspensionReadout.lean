module

public import OAI.NumberTheory.Transcendence.Geo.Affine.BertrandSuspensionBridge
import OAI.NumberTheory.Transcendence.Geo.Gauge.Construction
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open Cell Groups

/-- The suspension subquotient is preserved under a common readout of the
pair, the absolute cohomology, and the Tate line. -/
theorem SuspensionTransfer.readout_subquotient [HBFinite] [KunB]
    {L : IntermediateField ℚ ℂ} {I : Type}
    {K : Type} [Field K] (s : K →+* ℂ) (h : SuspensionTransfer)
    {X D W : SchFT K} (f : W ⟶ X) [IsClosedImmersion f.hom]
    {d : D ⟶ X} [IsClosedImmersion d.hom] (S : Suspension d) (i t : ℤ)
    (e : Set.range f.hom = Set.range d.hom)
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (b : (pair f).BBasis s i n) (c : (single S.space).BBasis s (i + 1) m)
    {read : RSys.Gen L I → Gauge s}
    {U : RSys L I n} {V : RSys L I m} {τ : RSys L I Unit}
    (hU : RSys.Reads read ((pair f).gsys s i b) U)
    (hV : RSys.Reads read ((single S.space).gsys s (i + 1) c) V)
    (hτ : RSys.Reads read (GSys.tate s) τ) :
    (U.tateTwist τ t).Subquotient (V.tateTwist τ (t + 1)) := by
  have hf : (((pair f).gsys s i b).tateTwist (GSys.tate s) t).Subquotient
      ((PairVertex.of f i t).canon s) :=
    (isomorphic_gsys_basis s b ((pair f).finBBasis s i)).subquotient.tateTwist _ _
  exact (hf.trans (h.canon_subquotient s f S i t e c)).of_reads
    (hU.tateTwist hτ t) (hV.tateTwist hτ (t + 1))

end OAI.NumberTheory.Transcendence.TopAffine

#print axioms OAI.NumberTheory.Transcendence.TopAffine.SuspensionTransfer.readout_subquotient
