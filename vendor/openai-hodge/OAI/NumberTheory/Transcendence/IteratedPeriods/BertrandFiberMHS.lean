module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandFiberHodgeCoordinates
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.Groups.VecDescent

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

namespace Bertrand325

variable [Geo.Mixed] {k : Type} [Field k] {s : k →+* ℂ}
  {Y : Cell (SchFT k)} {i : ℤ} {n : Type} [Fintype n] [DecidableEq n]

/-- Actual fiber MHS, transported to the rational Betti coordinates of the
frame. The rational weight filtration and opposition are geometric. -/
def actualMHSOfFrame (r : Y.Frames s i n) : MHS n where
  W w := (Y.W s ℂ i w).comap r.B
  F p := (Y.F s i p).comap r.B
  defined_W w := by
    let bQ := r.b.equivFun.symm.toLinearMap
    have hs : ∀ v : n → ℚ, r.B (vecMap (algebraMap ℚ ℂ) v) =
        Y.castB (Sp.pt s) i ℚ ℂ (bQ v) := by
      intro v
      obtain ⟨x,rfl⟩ := r.b.equivFun.surjective v
      change r.B (vecMap (algebraMap ℚ ℂ) (r.b.equivFun x)) =
        Y.castB (Sp.pt s) i ℚ ℂ (r.b.equivFun.symm (r.b.equivFun x))
      rw [LinearEquiv.symm_apply_apply]
      exact r.B_repr x
    have hw := (isBC_vecMap _).spanMap_comap (Y.isBC_coeffRat ℂ s i) hs (Y.W s ℚ i w)
    rw [Cell.spanMap_W_rat] at hw
    rw [← hw]
    exact definedOver_vecSpan _
  opposed := by
    have hbar (v : n → ℂ) : Y.barB s i (r.B v) = r.B (star v) := by
      simp only [Cell.Frames.B_apply, map_sum, map_smulₛₗ, Cell.Frames.bc, Cell.barB_castB]
      rfl
    have hcomm (p : ℤ) :
        conjSub ((Y.F s i p).comap r.B) = (Y.barF s i p).comap r.B := by
      ext v
      rw [mem_conjSub, Submodule.mem_comap, Submodule.mem_comap, Cell.mem_barF, hbar]
    simp_rw [hcomm]
    exact (Y.isOpposed s i).comap_bijective r.bijective_B

variable {A : Type} [CommRing A] {X : Cell (SchFT A)}
  {x : A →+* ℂ} (b : Basis n ℚ (X.HB (Sp.pt x) ℚ i))
  {t : A →+* k} (f : Cell.Along Y X (Sp.map t))
  (e : (Sp.map t).pt (Sp.pt s) = Sp.pt x)

include e in
/-- Any actual Cartesian pullback and rational Betti basis yield a genuine
fiber mixed Hodge structure, independently of the de Rham frame choice. -/
theorem exists_actual_fitsMHS_of_cart (hf : f.IsCart) :
    ∃ M : MHS n, FitsMHS (Sp.pt x) b M := by
  let bEq : X.HB (Sp.pt x) ℚ i ≃ₗ[ℚ] Y.HB (Sp.pt s) ℚ i :=
    LinearEquiv.ofBijective (f.pullB ℚ i e) (hf.bijective_pullB ℚ i e)
  let b' := b.map bEq
  let d := Module.Free.chooseBasis k (Y.HD i)
  let r : Y.Frames s i n := ⟨b', d.reindex
    (((Y.isBC_period s i).basis d).indexEquiv (Y.castBasis (Sp.pt s) i ℚ ℂ b'))⟩
  have hb (j : n) : f.pullB ℚ i e (b j) = r.b j := by
    change f.pullB ℚ i e (b j) = b' j
    exact (Module.Basis.map_apply b bEq j).symm
  have hB : (f.pullB ℂ i e).comp (betti b) = r.B := by
    apply LinearMap.ext
    intro v
    change f.pullB ℂ i e (betti b v) = betti r.b v
    simp only [betti, Fintype.linearCombination_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
    rw [← hb]
    exact (f.postS_pullB i e (algebraMap ℚ ℂ).toAddMonoidHom (b j)).symm
  refine ⟨actualMHSOfFrame r, (fitsMHS_iff_cartesian_hodge_coordinates b f e hf _).mpr ?_⟩
  rw [hB]
  exact ⟨fun _ => rfl, fun _ => rfl⟩

include e in
/-- Uniqueness of the MHS in any fixed geometric marking. -/
theorem fitsMHS_unique_from_cart (hf : f.IsCart) {M N : MHS n}
    (hM : FitsMHS (Sp.pt x) b M) (hN : FitsMHS (Sp.pt x) b N) :
    M = N := by
  obtain ⟨hMW, hMF⟩ := (fitsMHS_iff_cartesian_hodge_coordinates b f e hf M).mp hM
  obtain ⟨hNW, hNF⟩ := (fitsMHS_iff_cartesian_hodge_coordinates b f e hf N).mp hN
  exact MHS.ext (funext fun w => (hMW w).trans (hNW w).symm)
    (funext fun p => (hMF p).trans (hNF p).symm)

/-- The canonical complex base change supplies existence and uniqueness at
every point, including those outside a chosen analytic chart. -/
theorem existsUnique_actual_fitsMHS :
    ∃! M : MHS n, FitsMHS (Sp.pt x) b M := by
  let u := X.bc (Sp.map x)
  let eu := hol_pt_comp (RingHom.id_comp x)
  have hu := X.isCart_bc (Sp.map x)
  exact existsUnique_of_exists_of_unique (exists_actual_fitsMHS_of_cart b u eu hu)
    (fun _ _ => fitsMHS_unique_from_cart b u eu hu)

end Bertrand325
