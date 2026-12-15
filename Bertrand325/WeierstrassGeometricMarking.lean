/-
Adapted from MarkingsProof.move, MarkingsProof.through and
MarkingsProof.integral_basis in OpenAI's Math AI Lean release, Apache 2.0,
revision 0a7d702. We use the geometric stiffness and integral Betti transport.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiMarking
public import OAI.NumberTheory.Transcendence.Lefschetz.Stiff
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open scoped unitInterval

variable {H : Hall} {n : Type} {X : Cell (SchFT H.A)} {i : ℤ}

local notation "L" => H.seat.comp H.loc

theorem geometricMarking_move
    (hX : X.Stiff (SFT.anOver (Sp H.A)) (.id _)) (m : Marking H n X i)
    {s t : H.Mark} (q : Path.Homotopic.Quotient s t) (j : n) :
    hX.tr ℚ i (q.map L) (m.b s j) = m.b t j := by
  rw [Cell.Stiff.tr_map]
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  obtain ⟨x,hx⟩ := m.flat q.toContinuousMap j
  have eq u v (e : q u = v) :
      X.evB ℚ i ((L).comp q.toContinuousMap) u (congrArg L e) x = m.b v j := by
    subst v
    exact hx u
  rw [← eq _ _ q.source, ← eq _ _ q.target]
  exact (hX.comp L).tr_path ℚ i q x

/-- A genuine Betti stiffness witness produces the flat marking through a
prescribed basis on the simply connected marking space. -/
theorem geometricMarking_through [SimplyConnectedSpace H.Mark]
    (hX : X.Stiff (SFT.anOver (Sp H.A)) (.id _))
    (s : H.Mark) (b : Basis n ℚ (X.HB (L s) ℚ i)) :
    ∃! m : Marking H n X i, m.b s = b := by
  have g : X.Stiff (SFT.anOver _) L := hX.comp L
  let q t : Path.Homotopic.Quotient s t := .mk (PathConnectedSpace.somePath _ _)
  refine ⟨⟨fun t => b.map (g.tr ℚ i (q t)), ?_⟩, ?_, ?_⟩
  · intro a j
    obtain ⟨x,hx⟩ := (g.bijective ℚ i a 0 (.interval _) rfl).2 (g.tr ℚ i (q (a 0)) (b j))
    refine ⟨x, fun t => ?_⟩
    have := (Betti.Collapses.interval 0).contractibleSpace
    let p : Path.Homotopic.Quotient 0 t := .mk (PathConnectedSpace.somePath _ _)
    erw [Basis.map_apply, Subsingleton.elim (q (a t)) ((q (a 0)).trans (p.map a)),
      Cell.Stiff.tr_trans_apply, ← hx]
    exact (g.tr_map_ev ℚ i a p x).symm
  · change b.map (g.tr ℚ i (q s)) = _
    ext j
    erw [Basis.map_apply, Subsingleton.elim (q s) (.refl _), Cell.Stiff.tr_refl]
    rfl
  · rintro m hm
    have h : Function.Injective (Marking.b (H := H) (X := X) (n := n) (i := i)) := by
      rintro ⟨_,_⟩ ⟨_,_⟩ e
      cases e
      rfl
    refine h ?_
    ext t j
    erw [Basis.map_apply, ← geometricMarking_move hX m (q t), Cell.Stiff.tr_map, hm]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- An integral lattice basis at one mark stays an integral lattice basis
at every mark, by the same geometric transport for ℤ and ℚ. -/
theorem geometricMarking_integralSpan [PathConnectedSpace H.Mark]
    (hX : X.Stiff (SFT.anOver (Sp H.A)) (.id _)) (m : Marking H n X i)
    (s : H.Mark) (hs : Submodule.span ℤ (Set.range (m.b s)) = LinearMap.range (X.castB (L s) i ℤ ℚ)) :
    ∀ t, Submodule.span ℤ (Set.range (m.b t)) = LinearMap.range (X.castB (L t) i ℤ ℚ) := by
  intro t
  let q : Path.Homotopic.Quotient s t := .mk (PathConnectedSpace.somePath _ _)
  let u : X.HB (L s) ℤ i ≃ₗ[ℤ] X.HB (L t) ℤ i := hX.tr ℤ i (q.map L)
  let v : X.HB (L s) ℚ i ≃ₗ[ℚ] X.HB (L t) ℚ i := hX.tr ℚ i (q.map L)
  have : IsScalarTower ℤ ℤ (X.HB (L t) ℚ i) := ⟨fun a b x => mul_smul a b x⟩
  have hs' : X.IntegralBasis (L s) i (m.b s) := hs
  change X.IntegralBasis (L t) i (m.b t)
  refine hs'.transport (S := ℤ) (W := X.HB (L t) ℚ i) u (v.toLinearMap.restrictScalars ℤ)
    (hX.postS_tr ℤ i (algebraMap ℤ ℚ).toAddMonoidHom (q.map L)) ?_
    (fun j => (geometricMarking_move hX m q j).symm)
  rw [u.surjective.range_eq, Submodule.span_univ]

end Bertrand325
