module

public import OAI.NumberTheory.Transcendence.Geo.Along.Naive
public import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
public import OAI.NumberTheory.Transcendence.Geo.Log.SecInto
public import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler
public import OAI.NumberTheory.Transcendence.Geo.Point.Aff
public import OAI.NumberTheory.Transcendence.Geo.Cx.TermBC
public import OAI.NumberTheory.Transcendence.Lefschetz.HSOps

@[expose] public noncomputable section

namespace Bertrand325

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Opposite Geo LogFam LogSch Cell
open scoped KaehlerDifferential

section Affine
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

local notation "𝒟" => (LogFam.rd (algebraMap R S))

/-- Ordinary affine one-forms in the actual global de Rham complex. -/
def affineKaehlerDegreeOne : Ω[S⁄R] ≃ₗ[S] (𝒟).cdga.Piece 1 :=
  (show Ω[S⁄R] ≃ₗ[S] (𝒟).Omega from
    Diff.ordEquiv (Prelog.trivHom (Prelog.triv S) (algebraMap R S))).trans (𝒟).gen

@[simp] theorem affineKaehlerDegreeOne_D (x : S) :
    affineKaehlerDegreeOne R S (KaehlerDifferential.D R S x) = (𝒟).dx₁ x := by
  unfold affineKaehlerDegreeOne
  exact (congrArg ((𝒟).gen : (𝒟).Omega → (𝒟).cdga.Piece 1)
    (Diff.ordEquiv_D (Prelog.trivHom (Prelog.triv S) (algebraMap R S)) x)).trans ((𝒟).gen_dx x)

variable [Algebra.FiniteType R S]

local notation "𝑋" => (SFT.aff R S)
local notation "𝒜" => (CategoryTheory.Functor.obj (LogFam.ofSFT (Sp R)) 𝑋)
local notation "𝒞" => (CategoryTheory.Functor.obj (NΓ R) (op 𝑋))

def affineRingCoord : (𝒜).RingCoord ⊤ (algebraMap R S) :=
  (𝒜).spCoord (algebraMap R S) (𝟙 _) (𝟙 _) (by
    change Sp.map (algebraMap R S) ≫ 𝟙 _ = 𝟙 _ ≫ Sp.map (algebraMap R S)
    simp)

theorem affineRingCoord_bijective (i : ℤ) :
    Function.Bijective ((affineRingCoord R S).toSec.f i) := by
  have h := (𝒜).affineModel_spCoord (algebraMap R S) (𝟙 _) (𝟙 _)
    (by
      change Sp.map (algebraMap R S) ≫ 𝟙 _ = 𝟙 _ ≫ Sp.map (algebraMap R S)
      simp)
    (unitsMap_strict (𝑋).π)
  exact h.toSec_bij i

def affineKahlerSections : Ω[S⁄R] →ₗ[R] (𝒞).E 1 where
  toFun ω := (affineRingCoord R S).toSec.f 1 (affineKaehlerDegreeOne R S ω)
  map_add' a b := by rw [map_add, map_add]
  map_smul' r ω := by
    have he : affineKaehlerDegreeOne R S (r • ω) =
      algebraMap R S r • affineKaehlerDegreeOne R S ω := by
      rw [← IsScalarTower.algebraMap_smul S r ω, map_smul]
    exact (congrArg ((affineRingCoord R S).toSec.f 1) he).trans
      (spCoord_toSec_smul (X := 𝒜) (algebraMap R S) (𝟙 _) (𝟙 _) _ 1 r
        (affineKaehlerDegreeOne R S ω))

theorem affineKahlerSections_bijective : Function.Bijective (affineKahlerSections R S) :=
  (affineRingCoord_bijective R S 1).comp (affineKaehlerDegreeOne R S).bijective

@[simp] theorem affineKahlerSections_D (x : S) :
    affineKahlerSections R S (KaehlerDifferential.D R S x) =
      (𝒞).d (show (0 : ℤ) + 1 = 1 by rfl) ((affineRingCoord R S).toSec.f 0 ((𝒟).base x)) := by
  change (affineRingCoord R S).toSec.f 1 (affineKaehlerDegreeOne R S _) = _
  rw [affineKaehlerDegreeOne_D, ← (𝒟).diff_base]
  exact ((affineRingCoord R S).toSec.comm _ _).symm

variable [Smooth (Sp.map (algebraMap R S))]
  (h : ∀ p : Sp S, (Sp.map (algebraMap R S)).rdim p = 1)

include h in
theorem affineSections_one_cycle (ω : (𝒞).E 1) : (𝒞).Cycle ω := by
  letI : Smooth (𝑋).π := inferInstanceAs (Smooth (Sp.map (algebraMap R S)))
  letI : Subsingleton ((𝒞).E (1 + 1)) := NΓ_subsingleton_high 𝑋 fun p => by
    change ((Sp.map (algebraMap R S)).rdim p : ℤ) < 1 + 1
    rw [h p]
    decide
  exact Subsingleton.elim _ _

def affineKaehlerCohomologyMap : Ω[S⁄R] →ₗ[R] (𝒞).H 1 :=
  ((𝒞).clLinear R 1).comp ((affineKahlerSections R S).codRestrict
    ((𝒞).cycleSub R 1) fun ω => affineSections_one_cycle R S h _)

theorem affineKaehlerCohomologyMap_ker :
    LinearMap.ker (affineKaehlerCohomologyMap R S h) =
      LinearMap.range (KaehlerDifferential.D R S).toLinearMap := by
  ext ω
  rw [LinearMap.mem_ker]
  change (𝒞).cl (affineKahlerSections R S ω) = 0 ↔ _
  rw [Cx.cl_eq_zero (affineSections_one_cycle R S h _), Cx.bdry_iff (show (0 : ℤ) + 1 = 1 by rfl)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨a, rfl⟩ := (affineRingCoord_bijective R S 0).2 v
    obtain ⟨g, rfl⟩ := (𝒟).base.surjective a
    exact ⟨g, (affineKahlerSections_bijective R S).1
      ((affineKahlerSections_D R S g).trans hv)⟩
  · rintro ⟨g, rfl⟩
    refine ⟨(affineRingCoord R S).toSec.f 0 ((𝒟).base g), ?_⟩
    exact (affineKahlerSections_D R S g).symm

theorem affineKaehlerCohomologyMap_surjective :
    Function.Surjective (affineKaehlerCohomologyMap R S h) := by
  intro y
  obtain ⟨ω, _, rfl⟩ := Cx.cl_surj y
  obtain ⟨v, hv⟩ := (affineKahlerSections_bijective R S).2 ω
  exact ⟨v, congrArg (𝒞).cl hv⟩

/-- The quotient by actual exact one-forms computes degree-one naïve de Rham
cohomology of a smooth affine family of relative dimension one. -/
def affineKaehlerHN :
    (Ω[S⁄R] ⧸ LinearMap.range (KaehlerDifferential.D R S).toLinearMap) ≃ₗ[R]
      (Cell.single 𝑋).HN 1 := by
  let a := affineKaehlerCohomologyMap R S h
  let e := ((LinearMap.range (KaehlerDifferential.D R S).toLinearMap).quotEquivOfEq
    (LinearMap.ker a) (affineKaehlerCohomologyMap_ker R S h).symm).trans
    (a.quotKerEquivOfSurjective (affineKaehlerCohomologyMap_surjective R S h))
  let u := (Ninto R).app (op 𝑋)
  let b := u.HLinear (Ninto_linear (K := R) (op 𝑋)) 1
  have hu : Function.Bijective b := Ninto_qiso_affine 𝑋 1
  let j := Cell.ofCxIso R 1 (Cell.cohSingleIso (N R) 𝑋) (Cell.cohSingleIso_linear (N R) R 𝑋)
  exact (e.trans (.ofBijective b hu)).trans j.symm

theorem affineKaehlerHN_mk (ω : Ω[S⁄R]) :
    (Cell.cohSingleIso (N R) 𝑋).hom.H 1
      (affineKaehlerHN R S h (Submodule.Quotient.mk ω)) =
    ((Ninto R).app (op 𝑋)).H 1 ((𝒞).cl (affineKahlerSections R S ω)) := by
  let j := Cell.ofCxIso R 1 (Cell.cohSingleIso (N R) 𝑋) (Cell.cohSingleIso_linear (N R) R 𝑋)
  change j _ = _
  unfold affineKaehlerHN
  simp only [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rw [show (Cell.ofCxIso R 1 (Cell.cohSingleIso (N R) 𝑋)
    (Cell.cohSingleIso_linear (N R) R 𝑋)) = j from rfl,
    LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end Affine

section FormsNaturality
variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra T U]

/-- The ring square acts on native affine one-forms by its induced map
on the actual Kähler differentials. -/
theorem affineKaehlerDegreeOne_natural
    (f : R →+* T) (g : S →+* U)
    (h : g.comp (algebraMap R S) = (algebraMap T U).comp f)
    (L : Ω[S⁄R] →ₛₗ[g] Ω[U⁄T])
    (hL : ∀ x, L (KaehlerDifferential.D R S x) = KaehlerDifferential.D T U (g x))
    (ω : Ω[S⁄R]) :
    (LogFam.rdAllows f g h).pieceMap 1 (affineKaehlerDegreeOne R S ω) =
      affineKaehlerDegreeOne T U (L ω) := by
  have hw : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    rw [hL, affineKaehlerDegreeOne_D, affineKaehlerDegreeOne_D, Diff.Allows.pieceMap_dx₁]
  | zero => simp only [map_zero]
  | add u v _ _ hu hv => simp only [map_add, hu, hv]
  | smul x v _ hv => simp only [map_smulₛₗ, RingHom.id_apply, hv]
end FormsNaturality

end Bertrand325
