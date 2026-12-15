module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOpDefs

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate

variable (K : IntermediateField ℚ ℂ) (p : Nat.Primes)

/-- Betti, de Rham and one étale realization, in their compared frames. -/
def bettiDeRhamEtale : FrameRule K (HT ⊕ GK K) where
  slot
    | .inl t => FrameOp.hod t
    | .inr σ => FrameOp.et p σ.val

end Bertrand325
