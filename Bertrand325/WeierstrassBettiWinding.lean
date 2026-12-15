module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import OAI.NumberTheory.Transcendence.Geo.Betti.Path
public import OAI.NumberTheory.Transcendence.Lefschetz.HSOps
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Module Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem unitAddCircle_pathConnected : PathConnectedSpace UnitAddCircle :=
  QuotientAddGroup.mk_surjective.pathConnectedSpace QuotientAddGroup.continuous_mk

/-- The integral cohomology class on the circle which measures winding number. -/
def circleWindingClass (x : UnitAddCircle) : cohom ℤ UnitAddCircle 1 :=
  letI := unitAddCircle_pathConnected
  (Betti.characterEquiv (R := ℤ) x).symm (AddCircle.windingNumberIso x).toAdditive.toAddMonoidHom

theorem loopValue_circleWindingClass {x : UnitAddCircle} (p : Path x x) :
    loopValue p (circleWindingClass x) = AddCircle.windingNumber (.of (.mk p)) := by
  letI := unitAddCircle_pathConnected
  rw [← Betti.character_class, ← Betti.characterEquiv_apply (R := ℤ)]
  have h := (Betti.characterEquiv (R := ℤ) (A := ℤ) x).apply_symm_apply
    (AddCircle.windingNumberIso x).toAdditive.toAddMonoidHom
  have e := DFunLike.congr_fun h (Betti.loopClass p)
  exact e

variable {S : Scheme.{0}}

def cellLoopEvaluation (X : SFT S) (s : S.pt ℂ) {x : (SFT.anFunctor s).obj X}
    (p : Path x x) (R : Type) [CommRing R] : (Cell.single X).HB s R 1 →ₗ[R] R where
  toFun u := loopValue p (Cell.singleS (SFT.anFunctor s) R 1 X u)
  map_add' u v := by rw [map_add (Cell.singleS (SFT.anFunctor s) R 1 X), map_add]
  map_smul' r u := by
    rw [map_smul (Cell.singleS (SFT.anFunctor s) R 1 X), loopValue_smul]
    rfl

/-- A rational basis dual to the two coordinate loops spans the actual
integral Betti lattice whenever the two circle projections have unit
diagonal winding and are constant along the other loop. -/
theorem singleCell_dualLoops_integralSpan (X : SFT S) (s : S.pt ℂ)
    (b : Basis (Fin 2) ℚ ((Cell.single X).HB s ℚ 1))
    (ℓ : Fin 2 → (x : (SFT.anFunctor s).obj X) × Path x x)
    (q : Fin 2 → C((SFT.anFunctor s).obj X, UnitAddCircle))
    (hd : ∀ i j, cellLoopEvaluation X s (ℓ i).2 ℚ (b j) = if i = j then 1 else 0)
    (hDiag : ∀ j, AddCircle.windingNumber (.of (.mk ((ℓ j).2.map (q j).continuous))) = 1)
    (hOff : ∀ i j, i ≠ j → ∀ t, q j ((ℓ i).2 t) = q j (ℓ i).1) :
    Submodule.span ℤ (Set.range b) = LinearMap.range ((Cell.single X).castB s 1 ℤ ℚ) := by
  let φ (R : Type) [CommRing R] (i : Fin 2) := cellLoopEvaluation X s (ℓ i).2 R
  let cast := (Cell.single X).castB s 1 ℤ ℚ
  have hc (u : (Cell.single X).HB s ℤ 1) (i : Fin 2) :
      φ ℚ i (cast u) = algebraMap ℤ ℚ (φ ℤ i u) := by
    change loopValue (ℓ i).2 ((Cell.singleS (SFT.anFunctor s) ℚ 1 X)
      ((Cell.single X).castB s 1 ℤ ℚ u)) =
        algebraMap ℤ ℚ (loopValue (ℓ i).2 (Cell.singleS (SFT.anFunctor s) ℤ 1 X u))
    rw [Cell.castB_apply, Cell.singleS_postS, loopValue_post] <;> rfl
  have he : LinearMap.pi (φ ℚ) = b.equivFun.toLinearMap := by
    apply b.ext
    intro i
    funext j
    simp [φ, hd, eq_comm]
  have hcoord (u : (Cell.single X).HB s ℚ 1) (i : Fin 2) : φ ℚ i u = b.equivFun u i :=
    congrFun (DFunLike.congr_fun he u) i
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let a := circleWindingClass (q j (ℓ j).1)
    let u := (Cell.singleS (SFT.anFunctor s) ℤ 1 X).symm (pullH ℤ (q j) 1 a)
    refine ⟨u, b.equivFun.injective ?_⟩
    funext i
    rw [← hcoord (cast u) i, ← hcoord (b j) i, hc, hd]
    have hu : φ ℤ i u = loopValue ((ℓ i).2.map (q j).continuous) a := by
      change loopValue (ℓ i).2 ((Cell.singleS (SFT.anFunctor s) ℤ 1 X)
        ((Cell.singleS (SFT.anFunctor s) ℤ 1 X).symm (pullH ℤ (q j) 1 a))) = _
      rw [LinearEquiv.apply_symm_apply, pullH_apply, loopValue_pull]
    rw [hu]
    by_cases hij : i = j
    · subst i
      change algebraMap ℤ ℚ (loopValue ((ℓ j).2.map (q j).continuous)
        (circleWindingClass (q j (ℓ j).1))) = _
      rw [loopValue_circleWindingClass, hDiag]
      simp
    · have hp : (ℓ i).2.map (q j).continuous = Path.refl (q j (ℓ i).1) := by
        ext t
        exact hOff i j hij t
      rw [hp, loopValue_refl]
      simp [hij]
  · rintro _ ⟨u, rfl⟩
    rw [← b.sum_equivFun (cast u)]
    apply Submodule.sum_mem
    intro i _
    rw [← hcoord (cast u) i, hc, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ (φ ℤ i u) (Submodule.subset_span (Set.mem_range_self i))

end Bertrand325

