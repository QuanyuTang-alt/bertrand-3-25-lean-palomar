module

public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the integral Betti lattice along a Cartesian
geometric comparison is the actual integral lattice in the new fiber. -/
theorem integralBettiLattice_pullB {S T : Scheme.{0}} {f : T ⟶ S}
    {X : Cell (SFT S)} {Y : Cell (SFT T)} {u : Cell.Along Y X f}
    (hu : u.IsCart) {x : S.pt ℂ} {y : T.pt ℂ} (e : f.pt y = x) (i : ℤ) :
    Submodule.map ((u.pullB ℚ i e).restrictScalars ℤ) (LinearMap.range (X.castB x i ℤ ℚ)) =
      LinearMap.range (Y.castB y i ℤ ℚ) := by
  let eℤ := hu.pullBEquiv ℤ i e
  let mapℚ := (u.pullB ℚ i e).restrictScalars ℤ
  have hc : mapℚ.comp (X.castB x i ℤ ℚ) = (Y.castB y i ℤ ℚ).comp eℤ.toLinearMap := by
    ext z
    exact (u.postS_pullB i e (algebraMap ℤ ℚ).toAddMonoidHom z).symm
  change Submodule.map mapℚ _ = _
  calc
    _ = LinearMap.range (mapℚ.comp (X.castB x i ℤ ℚ)) :=
      (LinearMap.range_comp (X.castB x i ℤ ℚ) mapℚ).symm
    _ = LinearMap.range ((Y.castB y i ℤ ℚ).comp eℤ.toLinearMap) := congrArg LinearMap.range hc
    _ = _ := LinearMap.range_comp_of_range_eq_top _ eℤ.range

set_option backward.isDefEq.respectTransparency false in
/-- An integral calibrated basis in the specialized affine cell pulls
back to an integral basis in the original comparison fiber. -/
theorem integralBettiLattice_of_specializedBasis {S T : Scheme.{0}} {f : T ⟶ S}
    {X : Cell (SFT S)} {Y : Cell (SFT T)} {u : Cell.Along Y X f}
    (hu : u.IsCart) {x : S.pt ℂ} {y : T.pt ℂ} (e : f.pt y = x) (i : ℤ)
    {n : Type} (b : Basis n ℚ (X.HB x ℚ i))
    (hy : Submodule.span ℤ (Set.range (b.map (hu.pullBEquiv ℚ i e))) =
      LinearMap.range (Y.castB y i ℤ ℚ)) :
    Submodule.span ℤ (Set.range b) = LinearMap.range (X.castB x i ℤ ℚ) := by
  let m := (u.pullB ℚ i e).restrictScalars ℤ
  have hm : Function.Injective m := (hu.bijective_pullB ℚ i e).injective
  apply Submodule.map_injective_of_injective hm
  calc
    _ = Submodule.span ℤ (Set.range (b.map (hu.pullBEquiv ℚ i e))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    _ = LinearMap.range (Y.castB y i ℤ ℚ) := hy
    _ = _ := (integralBettiLattice_pullB hu e i).symm

end Bertrand325
