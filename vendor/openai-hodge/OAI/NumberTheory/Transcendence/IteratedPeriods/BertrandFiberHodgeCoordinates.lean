module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Fibers
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

namespace Bertrand325

variable [Mixed] {A : Type} [CommRing A] {X : Cell (SchFT A)}
  {i : ℤ} {n : Type} [Fintype n] [DecidableEq n]
  {x : A →+* ℂ} (b : Basis n ℚ (X.HB (Sp.pt x) ℚ i))
  {k : Type} [Field k] {t : A →+* k} {s : k →+* ℂ}
  {Y : Cell (SchFT k)} (f : Cell.Along Y X (Sp.map t))
  (e : (Sp.map t).pt (Sp.pt s) = Sp.pt x)

private theorem fiber_hodge_coordinates_to_complex (hf : f.IsCart) :
    let C := X.bch (Sp.map x)
    let c := X.bc (Sp.map x)
    let ec := hol_pt_comp (RingHom.id_comp x)
    (∀ w, (Y.W s ℂ i w).comap ((f.pullB ℂ i e).comp (betti b)) =
      (C.W (RingHom.id ℂ) ℂ i w).comap ((c.pullB ℂ i ec).comp (betti b))) ∧
    (∀ p, (Y.F s i p).comap ((f.pullB ℂ i e).comp (betti b)) =
      (C.F (RingHom.id ℂ) i p).comap ((c.pullB ℂ i ec).comp (betti b))) := by
  let C := X.bch (Sp.map x)
  let c := X.bc (Sp.map x)
  let ec := hol_pt_comp (RingHom.id_comp x)
  have he : s.comp t = x := Sp.ptEquiv.symm.injective ((hol_pt_comp rfl).symm.trans e)
  have hcomp : Sp.map s ≫ Sp.map t = Sp.map x := by rw [← Sp.map_comp, he]
  let m := hf.lift c (Sp.map s) hcomp
  have hm := hf.isCart_lift (X.isCart_bc (Sp.map x)) (Sp.map s) hcomp
  let em := hol_pt_comp (RingHom.id_comp s)
  let L := m.pullB ℂ i em
  have hL : Function.Bijective L := hm.bijective_pullB ℂ i em
  have assess := m.mapsHodge_pullB (s := s) (t := RingHom.id ℂ) i (RingHom.id_comp s)
  have pull_calc :
      L.comp ((f.pullB ℂ i e).comp (betti b)) = (c.pullB ℂ i ec).comp (betti b) := by
    apply LinearMap.ext
    intro v
    change L (f.pullB ℂ i e (betti b v)) = c.pullB ℂ i ec (betti b v)
    rw [← Cell.Along.pullB_comp' ℂ i em e (Sp.map x) hcomp m f,
      hf.lift_comp' c (Sp.map s) hcomp]
  constructor
  · intro w
    have strict := assess.map_W w
    rw [LinearMap.range_eq_top.mpr hL.surjective, top_inf_eq] at strict
    rw [← pull_calc, Submodule.comap_comp ((f.pullB ℂ i e).comp (betti b)) L,
      ← strict, Submodule.comap_map_eq_of_injective hL.injective]
  · intro p
    have strict := assess.map_F p
    rw [LinearMap.range_eq_top.mpr hL.surjective, top_inf_eq] at strict
    rw [← pull_calc, Submodule.comap_comp ((f.pullB ℂ i e).comp (betti b)) L,
      ← strict, Submodule.comap_map_eq_of_injective hL.injective]

/-- Actual Hodge filtrations on one Cartesian field fiber determine FitsMHS.
The comparison over any other field fiber factors through the same complex
fiber. The pullbacks to that common fiber are strict isomorphisms. -/
theorem fitsMHS_iff_cartesian_hodge_coordinates (hf : f.IsCart) (M : MHS n) :
    FitsMHS (Sp.pt x) b M ↔
    (∀ w, M.W w = (Y.W s ℂ i w).comap ((f.pullB ℂ i e).comp (betti b))) ∧
    (∀ p, M.F p = (Y.F s i p).comap ((f.pullB ℂ i e).comp (betti b))) := by
  constructor
  · intro h
    exact h s f e hf
  · rintro ⟨hW, hF⟩ k' _ s' t' Y' f' e' hf'
    obtain ⟨hw, hp⟩ := fiber_hodge_coordinates_to_complex b f e hf
    obtain ⟨hw', hp'⟩ := fiber_hodge_coordinates_to_complex b f' e' hf'
    exact ⟨fun w => (hW w).trans ((hw w).trans (hw' w).symm),
      fun p => (hF p).trans ((hp p).trans (hp' p).symm)⟩

end Bertrand325
