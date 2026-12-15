module

public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.Transcendence.Lefschetz.HSOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.Path
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped AlgebraicGeometry

variable {S : Scheme.{0}} {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]

/-- A trivialization of the actual complex-point probe gives a class on the
single cohomology cell whose evaluation is pullback of the fixed class
on every fiber. -/
theorem exists_probeB_of_productTrivialization (X : SFT S) (b : C(T, S.pt ℂ))
    (e : (SFT.anProbe b).obj X ≃ₜ T × Y) (i : ℤ) (c : cohom ℚ Y i) :
    ∃ w : (Cell.single X).probeB b ℚ i, ∀ t,
      Cell.singleS (SFT.anFunctor (b t)) ℚ i X ((Cell.single X).evB ℚ i b t rfl w) =
        pullH ℚ ((⟨fun x => (e x).2, continuous_snd.comp e.continuous⟩ :
          C((SFT.anProbe b).obj X, Y)).comp
          ((SpaceOver.ev b t rfl).app ((SFT.anOver S).obj X)).hom) i c := by
  let q : C((SFT.anProbe b).obj X, Y) := ⟨fun x => (e x).2, continuous_snd.comp e.continuous⟩
  let w := (Cell.singleS (SFT.anProbe b) ℚ i X).symm (pullH ℚ q i c)
  refine ⟨w, fun t => ?_⟩
  change Cell.singleS (SFT.anFunctor (b t)) ℚ i X
      ((Cell.single X).natS ℚ i (Functor.whiskerLeft (SFT.anOver S) (SpaceOver.ev b t rfl)) w) =
    pullH ℚ (q.comp ((SpaceOver.ev b t rfl).app ((SFT.anOver S).obj X)).hom) i c
  rw [Cell.singleS_natS, pullH_comp_apply]
  simp only [w, LinearEquiv.apply_symm_apply] <;> rfl

/-- The product trivialization restricts to a homeomorphism on an actual
single fiber of the probe. -/
def probeFibreHomeomorph (X : SFT S) (b : C(T, S.pt ℂ))
    (e : (SFT.anProbe b).obj X ≃ₜ T × Y) (he : ∀ u, (e u).1 = u.val.2)
    (t : T) : (SFT.anFunctor (b t)).obj X ≃ₜ Y := by
  let ev := ((SpaceOver.ev b t rfl).app ((SFT.anOver S).obj X)).hom
  have ht (y : Y) : (e.symm (t, y)).val.2 = t := by
    rw [← he (e.symm (t, y)), e.apply_symm_apply]
  let g (y : Y) : (SFT.anFunctor (b t)).obj X :=
    ⟨(e.symm (t, y)).val.1, (e.symm (t, y)).property.trans (congrArg b (ht y))⟩
  refine
    { toFun := fun x => (e (ev x)).2
      invFun := g
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (e.continuous.comp ev.continuous).snd
      continuous_invFun := (((continuous_subtype_val.comp e.symm.continuous).comp
        (continuous_const.prodMk continuous_id)).fst).subtype_mk _ }
  · intro x
    apply Subtype.ext
    change (e.symm (t, (e (ev x)).2)).val.1 = x.val
    rw [show (t, (e (ev x)).2) = e (ev x) from Prod.ext (he (ev x)).symm rfl,
      e.symm_apply_apply]
    rfl
  · intro y
    change (e (ev (g y))).2 = y
    have h : ev (g y) = e.symm (t, y) := by
      apply Subtype.ext
      exact Prod.ext rfl (ht y).symm
    rw [h, e.apply_symm_apply]

/-- Pullback from the constant factor to one fiber of the geometric cell. -/
def probeFibreCohom (X : SFT S) (b : C(T, S.pt ℂ))
    (e : (SFT.anProbe b).obj X ≃ₜ T × Y) (he : ∀ u, (e u).1 = u.val.2)
    (i : ℤ) (t : T) :
    cohom ℚ Y i ≃ₗ[ℚ] ((Cell.single X).HB (b t) ℚ i) :=
  let h := probeFibreHomeomorph X b e he t
  let r : C((SFT.anFunctor (b t)).obj X, Y) := ⟨h, h.continuous⟩
  (LinearEquiv.ofBijective (pullH ℚ r i)
    (pullH_bijective ℚ r h.isHomeomorph i)).trans
    (Cell.singleS (SFT.anFunctor (b t)) ℚ i X).symm

/-- Transport the fixed Betti basis to one fiber of the geometric cell. -/
def probeFibreBasis {n : Type} (X : SFT S) (b : C(T, S.pt ℂ))
    (e : (SFT.anProbe b).obj X ≃ₜ T × Y) (he : ∀ u, (e u).1 = u.val.2)
    (i : ℤ) (v : Module.Basis n ℚ (cohom ℚ Y i)) (t : T) :
    Module.Basis n ℚ ((Cell.single X).HB (b t) ℚ i) :=
  v.map (probeFibreCohom X b e he i t)

/-- The bases on fibers satisfy the exact single-cell flatness condition
on any probe with a fiber-preserving product trivialization. -/
theorem probeFibreBasis_flat {n : Type} (X : SFT S) (b : C(T, S.pt ℂ))
    (e : (SFT.anProbe b).obj X ≃ₜ T × Y) (he : ∀ u, (e u).1 = u.val.2)
    (i : ℤ) (v : Module.Basis n ℚ (cohom ℚ Y i)) (j : n) :
    ∃ w : (Cell.single X).probeB b ℚ i,
      ∀ t, (Cell.single X).evB ℚ i b t rfl w = probeFibreBasis X b e he i v t j := by
  obtain ⟨w, hw⟩ := exists_probeB_of_productTrivialization X b e i (v j)
  refine ⟨w, fun t => ?_⟩
  apply (Cell.singleS (SFT.anFunctor (b t)) ℚ i X).injective
  rw [hw]
  simp only [probeFibreBasis, probeFibreCohom, Module.Basis.map_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply] <;> rfl

private def probeLoopEval {Z : Type} [TopologicalSpace Z] {x : Z} (p : Path x x) :
    cohom ℚ Z 1 →ₗ[ℚ] ℚ where
  toFun u := loopValue p u
  map_add' u v := map_add _ u v
  map_smul' r u := loopValue_smul r p u

/-- Bases specified as dual to loops are flat when the projected loops give
the same pairing on the constant factor of the probe. -/
theorem probeDualLoopBasis_flat (X : SFT S) (b : C(T, S.pt ℂ))
    (e : (SFT.anProbe b).obj X ≃ₜ T × Y) (he : ∀ u, (e u).1 = u.val.2)
    (t₀ : T) (c : ∀ t, Module.Basis (Fin 2) ℚ ((Cell.single X).HB (b t) ℚ 1))
    (ℓ : ∀ t, Fin 2 → (x : ((SFT.anFunctor (b t)).obj X)) × Path x x)
    (hd : ∀ t i j, loopValue (ℓ t i).2
      (Cell.singleS (SFT.anFunctor (b t)) ℚ 1 X (c t j)) = if i = j then 1 else 0)
    (hℓ : ∀ t i (v : cohom ℚ Y 1),
      loopValue ((ℓ t i).2.map (probeFibreHomeomorph X b e he t).continuous) v =
        loopValue ((ℓ t₀ i).2.map (probeFibreHomeomorph X b e he t₀).continuous) v)
    (j : Fin 2) :
    ∃ z : (Cell.single X).probeB b ℚ 1, ∀ t, (Cell.single X).evB ℚ 1 b t rfl z = c t j := by
  let g (t) := probeFibreCohom X b e he 1 t
  let v := (c t₀).map (g t₀).symm
  obtain ⟨z, hz⟩ := probeFibreBasis_flat X b e he 1 v j
  refine ⟨z, fun t => (hz t).trans ?_⟩
  let f (t) := LinearMap.pi fun i => (probeLoopEval (ℓ t i).2).comp
    (Cell.singleS (SFT.anFunctor (b t)) ℚ 1 X).toLinearMap
  have hf (t) : f t = (c t).equivFun.toLinearMap := by
    apply (c t).ext
    intro i
    funext k
    simp [f, probeLoopEval, hd, eq_comm]
  have hft : Function.Injective (f t) := by
    rw [hf]
    exact (c t).equivFun.injective
  apply hft
  funext i
  have h_eval (u : T) (a : cohom ℚ Y 1) : f u (g u a) i =
      loopValue ((ℓ u i).2.map (probeFibreHomeomorph X b e he u).continuous) a := by
    let k := probeFibreHomeomorph X b e he u
    let r : C((SFT.anFunctor (b u)).obj X, Y) := ⟨k, k.continuous⟩
    change loopValue (ℓ u i).2 ((Cell.singleS (SFT.anFunctor (b u)) ℚ 1 X)
      ((Cell.singleS (SFT.anFunctor (b u)) ℚ 1 X).symm (pullH ℚ r 1 a))) = _
    rw [LinearEquiv.apply_symm_apply, pullH_apply]
    exact loopValue_pull r (ℓ u i).2 a
  calc
    f t (probeFibreBasis X b e he 1 v t j) i =
        loopValue ((ℓ t i).2.map (probeFibreHomeomorph X b e he t).continuous) (v j) :=
      h_eval t (v j)
    _ = loopValue ((ℓ t₀ i).2.map (probeFibreHomeomorph X b e he t₀).continuous) (v j) :=
      hℓ t i (v j)
    _ = f t₀ (c t₀ j) i := by
      have hv : g t₀ (v j) = c t₀ j := by simp [v]
      exact (h_eval t₀ (v j)).symm.trans (congrArg (fun a => f t₀ a i) hv)
    _ = f t (c t j) i := (hd t₀ i j).trans (hd t i j).symm

end Bertrand325

