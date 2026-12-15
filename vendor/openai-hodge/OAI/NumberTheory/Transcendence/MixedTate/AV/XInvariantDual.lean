module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XGlobal
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth

/-!
# Pairing invariant differentials with tangent vectors in a stalk
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Module DualNumber Opposite Geo
open scoped DualNumber

variable {k : Type} [Field k] {G : AGp (Sp k)}

namespace Invariant

attribute [local instance] stalkAlgebra

variable (G) (x : G.alg.X)

local notation "A" => Stalk G x
local notation "E" => stalk G x
local notation "ptx" => stalkPt G x

/-- Invariant forms in the stalk. -/
def gen (ℓ : Dual k G.ratLie) : (E).Omega :=
  (stalkRel G x).kaehler (invariant ℓ ptx)

lemma raw_gen (ℓ : Dual k G.ratLie) :
    raw G ℓ x = (E).ι (gen G x ℓ) := rfl

lemma exists_func (v : G.ratLie) :
    ∃ L : Dual (A) (E).Omega, ∀ ℓ, L (gen G x ℓ) = algebraMap k A (ℓ v) := by
  let t := s k A
  let w := G.extend t v
  let p : G.pt (thick t) := G.liftDual t ptx + w.dualPt
  have hp : G.redDual t p = ptx := by simp [p]
  have hx : p.val.support = x := by
    rw [← p.val.support_map (red A), ← val_redDual, hp, val_stalkPt, Scheme.pt.support_ptOs]
  let q : A →+* (A)[ε] := p.val.evalOs' x hx
  have qp : (ptx).val.map q = p.val := p.val.ptOs_map_evalOs' _ _
  have qfst : (red A).comp q = .id _ := by
    apply Scheme.ptOs_map_injective x
    rw [← val_stalkPt, ← Scheme.pt.map_map, qp, ← val_redDual, hp, Scheme.pt.map_id]
  have qbase : q.comp (G.alg.π.mapOs x) = (algebraMap A _).comp (G.alg.π.mapOs x) := by
    apply Scheme.ptOs_map_injective (G.alg.π x)
    rw [← Scheme.pt.map_map, ← Scheme.pt.map_map, ← Scheme.pt_ptOs, ← val_stalkPt,
      ← Scheme.pt.pt_map, qp, pt.property, pt.property]
  have fst (a : A) : (q a).fst = a := DFunLike.congr_fun qfst a
  have d : (E).IsOrd (RingHom.id A) (fun a => (q a).snd) :=
    { add := by simp
      mul := fun y z => by
        rw [map_mul, TrivSqZeroExt.snd_mul, fst, fst, op_smul_eq_smul]
        rfl
      const := by
        rintro _ ⟨a,rfl⟩
        change (q (G.alg.π.mapOs x a)).snd = _
        erw [← RingHom.comp_apply, qbase]; rfl
      chain := False.elim }
  obtain ⟨τ,h⟩ := d.rel_lift (LogSch.unitsMap_strict G.alg.π x)
  refine ⟨h.lift, fun ℓ => ?_⟩
  have hq : (s k A).map q = thick t := by
    rw [← (ptx).property, ← Scheme.pt.pt_map, qp, pt.property]
  refine (eval_invariant ℓ ptx (h.lift.comp (stalkRel G x).kaehler) q hq ?_).trans ?_
  · intro a
    erw [LinearMap.comp_apply, Relative.kaehler_D, Diff.IsDeriv.lift_dx]
    exact TrivSqZeroExt.ext (fst a) rfl
  · have e : G.map _ hq ptx = p := pt.ext (by rw [val_map, qp])
    rw [e]
    simp [p,w,t,s]

end Invariant
end OAI.NumberTheory.Transcendence.AGp
