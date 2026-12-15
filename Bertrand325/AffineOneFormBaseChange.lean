module

public import Bertrand325.AffineOneFormHN
public import OAI.NumberTheory.Transcendence.Geo.Log.SecBC

@[expose] public noncomputable section

namespace Bertrand325

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Opposite Geo LogFam LogSch Cell
open scoped KaehlerDifferential

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local simp] Cell.functor_comp_obj Cell.functor_id_obj

section
variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra T U] [Algebra.FiniteType R S] [Algebra.FiniteType T U]
  (f : R →+* T) (g : S →+* U)
  (h : g.comp (algebraMap R S) = (algebraMap T U).comp f)

local notation "𝑋" => (SFT.aff R S)
local notation "𝑌" => (SFT.aff T U)
local notation "𝑋ₗ" => (Functor.obj (LogFam.ofSFT (Sp R)) 𝑋)
local notation "𝑌ₗ" => (Functor.obj (LogFam.ofSFT (Sp T)) 𝑌)

include h in
theorem affineRingSquare_over : Sp.map g ≫ (𝑋).π = (𝑌).π ≫ Sp.map f := by
  change Sp.map g ≫ Sp.map (algebraMap R S) = Sp.map (algebraMap T U) ≫ Sp.map f
  rw [← Sp.map_comp, ← Sp.map_comp, h]

def affineRingSquareLog : (𝑌ₗ).Map (𝑋ₗ) (unitsMap (Sp.map f)) where
  hom := unitsMap (Sp.map g)
  w := toUnits_ext (affineRingSquare_over f g h)

theorem affineRingSquare_pullObj_NΓ :
    Cell.Along.pullObj (X := 𝑌) (Y := 𝑋) (NΓbase f) (Sp.map g) (affineRingSquare_over f g h) =
      DiffSpace.sections.map (affineRingSquareLog f g h).space := by
  let u := (affineRingSquare_over f g h)
  let a := SFT.liftBC (X := 𝑌) (Y := 𝑋) (Sp.map f) (Sp.map g) u
  let b : ((LogFam.ofSFT (Sp T)).obj ((𝑋).baseChange (Sp.map f))).Map 𝑋ₗ
      (unitsMap (Sp.map f)) := (naiveCart f).app 𝑋
  let c := (LogFam.ofSFT (Sp T)).map a
  change (DiffSpace.sections.map c.space).comp (DiffSpace.sections.map b.space) = _
  rw [← DiffSpace.Theory.map_comp DiffSpace.sections c.space b.space, ← Map.space_comp]
  apply congrArg (fun w => DiffSpace.sections.map w)
  apply Map.space_congr
  apply toUnits_ext
  change a.hom ≫ ((𝑋).cart (Sp.map f)).hom = Sp.map g
  exact SFT.liftBC_hom (X := 𝑌) (Y := 𝑋) (Sp.map f) (Sp.map g) u

theorem affineRingSquare_pull_sections (L : Ω[S⁄R] →ₛₗ[g] Ω[U⁄T])
    (hL : ∀ x, L (KaehlerDifferential.D R S x) = KaehlerDifferential.D T U (g x))
    (ω : Ω[S⁄R]) :
    (Cell.Along.pullObj (X := 𝑌) (Y := 𝑋) (NΓbase f) (Sp.map g) (affineRingSquare_over f g h)).f 1
      (affineKahlerSections R S ω) =
      affineKahlerSections T U (L ω) := by
  rw [affineRingSquare_pullObj_NΓ]
  change (DiffSpace.sections.map (affineRingSquareLog f g h).space).f 1
    ((affineRingCoord R S).toSec.f 1 (affineKaehlerDegreeOne R S ω)) =
    (affineRingCoord T U).toSec.f 1 (affineKaehlerDegreeOne T U (L ω))
  rw [← affineKaehlerDegreeOne_natural f g h L hL]
  apply (affineRingCoord R S).map_toSec (affineRingCoord T U)
    (affineRingSquareLog f g h) (LogFam.rdAllows f g h)
  intro z
  change (Sp.map g).rawMap ((𝟙 (Sp S) : Sp S ⟶ Sp S).spCoord z) = (𝟙 (Sp U) : Sp U ⟶ Sp U).spCoord (g z)
  rw [← Scheme.Hom.comp_spCoord, Category.comp_id,
    ← Scheme.Hom.spCoord_comp_map, Category.id_comp]

set_option maxHeartbeats 2500000 in
theorem affineRingSquare_pullObj_Ninto :
    (Cell.Along.pullObj (X := 𝑌) (Y := 𝑋) (Nbase f) (Sp.map g) (affineRingSquare_over f g h)).comp
      ((Ninto R).app (op 𝑋)) =
    ((Ninto T).app (op 𝑌)).comp
      (Cell.Along.pullObj (X := 𝑌) (Y := 𝑋) (NΓbase f) (Sp.map g) (affineRingSquare_over f g h)) := by
  let a := SFT.liftBC (X := 𝑌) (Y := 𝑋) (Sp.map f) (Sp.map g) (affineRingSquare_over f g h)
  have hn := congrArg (fun v => v.app (op 𝑋)) (Ninto_base f)
  change ((Nbase f).app (op 𝑋)).comp ((Ninto R).app (op 𝑋)) =
    ((Ninto T).app (op ((𝑋).baseChange (Sp.map f)))).comp ((NΓbase f).app (op 𝑋)) at hn
  change (((N T).map a.op).comp ((Nbase f).app (op 𝑋))).comp ((Ninto R).app (op 𝑋)) =
    ((Ninto T).app (op 𝑌)).comp (((NΓ T).map a.op).comp ((NΓbase f).app (op 𝑋)))
  rw [Cx.Hom.comp_assoc, hn, ← Cx.Hom.comp_assoc, (Ninto T).naturality a.op,
    Cx.Hom.comp_assoc]

variable [Smooth (Sp.map (algebraMap R S))] [Smooth (Sp.map (algebraMap T U))]
  (hX : ∀ p : Sp S, (Sp.map (algebraMap R S)).rdim p = 1)
  (hY : ∀ p : Sp U, (Sp.map (algebraMap T U)).rdim p = 1)

theorem affineKaehlerHN_pull_mk (L : Ω[S⁄R] →ₛₗ[g] Ω[U⁄T])
    (hL : ∀ x, L (KaehlerDifferential.D R S x) = KaehlerDifferential.D T U (g x))
    (ω : Ω[S⁄R]) :
    (Cell.Along.single (X := 𝑌) (Y := 𝑋) (Sp.map f) (Sp.map g) (affineRingSquare_over f g h)).pullN 1
      (affineKaehlerHN R S hX (Submodule.Quotient.mk ω)) =
      affineKaehlerHN T U hY (Submodule.Quotient.mk (L ω)) := by
  apply (Cx.isoHEquiv (Cell.cohSingleIso (N T) 𝑌) 1).injective
  change (Cell.cohSingleIso (N T) 𝑌).hom.H 1 _ = (Cell.cohSingleIso (N T) 𝑌).hom.H 1 _
  rw [Cell.Along.pullN_apply, Cx.square_H_apply (Cell.Along.pull_single (Nbase f) _ _),
    affineKaehlerHN_mk, affineKaehlerHN_mk,
    Cx.square_H_apply (affineRingSquare_pullObj_Ninto f g h)]
  rw [Cx.Hom.H_cl _ (affineSections_one_cycle R S hX _),
    affineRingSquare_pull_sections f g h L hL]

end

end Bertrand325
