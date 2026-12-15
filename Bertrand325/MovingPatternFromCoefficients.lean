module

public import Bertrand325.QuasiOrdering
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Unif
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry PeriodPair UpperHalfPlane
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry

variable {R : Type} [CommRing R]

/-- The invariant coordinates of the actual relative cubic determine its
moving lattice at the given complex point. -/
theorem cubicPattern_of_scaledCoefficients
    (C : MixedTate.Elliptic.Cubic (Sp R)) (a d : R)
    (hp : C.p = Sp.raw (-4*a)) (hq : C.q = Sp.raw (-4*d))
    (f : R →+* ℂ) (τ : ℍ) (w : ℂ) (hw : w ≠ 0)
    (ha : f a = -(scaledPeriodPair w hw τ).g₂ / 4)
    (hd : f d = -(scaledPeriodPair w hw τ).g₃ / 4) :
    C.Pattern (Sp.pt f) τ w := by
  let P := scaledPeriodPair w hw τ
  let L := scalePair (stdPair τ) w hw
  have e : L.lattice = P.lattice := movingPeriod_sameLattice τ w hw
  have h₂ : L.g₂ = P.g₂ := by
    rw [PeriodPair.g₂,PeriodPair.g₂,PeriodPair.G,PeriodPair.G,e]
  have h₃ : L.g₃ = P.g₃ := by
    rw [PeriodPair.g₃,PeriodPair.g₃,PeriodPair.G,PeriodPair.G,e]
  let k := scalePair_scale (stdPair τ) w hw
  apply (C.pattern_iff (b := Sp.pt f)).mpr
  refine ⟨hw,?_⟩
  rw [weave_apply, ← k.g₂, ← k.g₃,h₂,h₃,hp,hq]
  simp only [Sp.eval_raw,Sp.toRingHom_pt,map_mul,map_neg,map_ofNat,ha,hd]
  all_goals (apply Prod.ext <;> dsimp only <;> ring)

end Bertrand325
