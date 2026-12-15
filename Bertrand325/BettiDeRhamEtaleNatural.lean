module

public import Bertrand325.BettiDeRhamEtale
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOp

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate

variable (K : IntermediateField ℚ ℂ) (p : Nat.Primes)

theorem bettiDeRhamEtale_natural [ArchTheory] [ArtinKit] (hK : K ≤ qbar) :
    (bettiDeRhamEtale K p).Natural := by
  apply FrameRule.Natural.of_slot
  rintro (t | σ)
  · exact (ArchTheory.hod_natural t).mono le_top
  · exact FrameOp.et_natural p hK σ

end Bertrand325
