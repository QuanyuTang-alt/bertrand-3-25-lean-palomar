module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial

/-- The ideal of polynomial relations of an indexed family. -/
def relationIdeal {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (v : ι → A) : Ideal (MvPolynomial ι R) := RingHom.ker (aeval v).toRingHom

/-- Extending a block's relations by its variable map gives relations of the
full family. No independence premise is needed in this direction. -/
theorem map_relationIdeal_le {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (v : ι → A) (f : κ → ι) :
    Ideal.map (rename (R := R) f).toRingHom (relationIdeal (R := R) (v ∘ f)) ≤
      relationIdeal (R := R) v := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro P hP
  change rename f P ∈ relationIdeal (R := R) v
  change aeval (v ∘ f) P = 0 at hP
  change aeval v (rename f P) = 0
  rwa [aeval_rename]

/-- The sum of extended block ideals is contained in the full relation ideal.
The reverse inclusion is the geometric claim of the manuscript and is not
asserted here. -/
theorem iSup_block_relationIdeal_le {R A ι B : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (v : ι → A) {κ : B → Type*} (f : ∀ b, κ b → ι) :
    (⨆ b, Ideal.map (rename (R := R) (f b)).toRingHom (relationIdeal (R := R) (v ∘ f b))) ≤
      relationIdeal (R := R) v :=
  iSup_le (fun b => map_relationIdeal_le v (f b))

end Bertrand325
