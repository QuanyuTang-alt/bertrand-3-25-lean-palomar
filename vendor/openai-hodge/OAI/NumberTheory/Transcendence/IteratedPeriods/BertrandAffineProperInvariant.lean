module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineWeierstrassCalibrationProbe
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BertrandProjectiveClosedFormHodge
import OAI.NumberTheory.Transcendence.Modularity.EC.AV
import OAI.NumberTheory.Transcendence.MixedTate.AV.XGlobal
import OAI.NumberTheory.Transcendence.Geo.Log.Open
import OAI.NumberTheory.Transcendence.MixedTate.AV.XInvariantDual

@[expose] public noncomputable section

open Opposite AlgebraicGeometry CategoryTheory Module Function
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cell
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.LogFam

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame

open WeierstrassCurve.Affine

variable {K : Type} [Field K]
variable (s : ShortWeierstrassModel K)

private abbrev G := s.ellipticCurve.agp

open Polynomial in
private lemma unit_A (z : A s) (h : IsUnit z) : ∃ a, z = incl s a := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  have e := degree_eq_zero_of_isUnit (h.map (Algebra.norm (Polynomial K)))
  rw [CoordinateRing.degree_norm_smul_basis] at e
  have hq : q = 0 := by
    by_contra hq
    have := (le_max_right ..).trans_eq e
    rw [degree_eq_natDegree hq] at this
    exact absurd this (by norm_cast)
  have hp : p.degree ≤ 0 := by
    have := (le_max_left ..).trans_eq e
    by_cases h : p = 0
    · simp [h]
    rw [degree_eq_natDegree h] at this ⊢
    rw [two_smul] at this
    norm_cast at this ⊢
    omega
  refine ⟨p.coeff 0, ?_⟩
  conv_lhs => rw [eq_C_of_degree_le_zero hp, hq, zero_smul, add_zero, Algebra.smul_def, mul_one]
  rfl

local instance : Nontrivial (C s) := (iso s).injective.nontrivial

private lemma unit (z : C s) (h : IsUnit z) : ∃ a, z = k s a ∧ a ≠ 0 := by
  obtain ⟨a,e⟩ := unit_A s _ (h.map (iso s).symm)
  have : z = k s a := by rw [← iso_inc, ← e, RingEquiv.apply_symm_apply]
  exact ⟨a, this, fun ha => h.ne_zero (by rw [this, ha, map_zero])⟩

private abbrev pull {X Y : SchFT K} (f : X ⟶ Y) : (forms Y).E 1 →+ (forms X).E 1 :=
  ((NΓ K).map f.op).f 1

/-! ## Divisibility by the invariant form on an affine open -/

private abbrev fam (X : SchFT K) := (ofSFT _).obj X
private abbrev stalk (X : SchFT K) (z : X.X) := (fam X).diff.stalk z
private abbrev fiber (X : SchFT K) (z : X.X) := (stalk X z).cdga.Piece 1

variable {X Y : SchFT K}

/-- Germ evaluation. -/
private def atStalk (w : (forms X).E 1) (z : X.X) : fiber X z :=
  w.app z ()

private lemma at_smul (r : R X) (w : (diff X).cdga.Piece 1) (z) :
    atStalk (ingo X (r • w)) z = X.X.germOs ⊤ z trivial r • atStalk (ingo X w) z := by
  have e : (fam X).globalCoord.stalk z ⟨trivial⟩ r = _ :=
    (fam X).globalCoord_coords r z
  erw [← e]
  exact (((fam X).globalCoord.allows z ⟨trivial⟩).pieceMap 1).map_smulₛₗ r w

private def move (f : X ⟶ Y) (z : X.X) :
    fiber Y (f.hom z) →ₛₗ[f.hom.mapOs z] fiber X z :=
  ((((ofSFT _).map f).allows z).pieceMap 1)

private lemma at_pull (f : X ⟶ Y) (w : (forms Y).E 1) (z) :
    atStalk (pull f w) z = move f z (atStalk w (f.hom z)) := rfl

private lemma bijective_move (f : X ⟶ Y) [IsOpenImmersion f.hom] (z) :
    Bijective (move f z) := naive_bijective_stalk_open f z 1

/-- If all germ evaluations are primitive, pulling back to an open chart and
finding a common factor forces the factor to be a unit. -/
private lemma common_factor (f : X ⟶ Y) [IsOpenImmersion f.hom]
    (w : (forms Y).E 1)
    (hw : ∀ y, ∃ L : Dual (Y.X.Os y) (fiber Y y), L (atStalk w y) = 1)
    (u : (diff X).cdga.Piece 1) (r : R X) (hr : pull f w = ingo X (r • u)) :
    IsUnit r := by
  apply X.X.toRingedSpace.isUnit_of_isUnit_germ
  intro z _
  obtain ⟨L,hL⟩ := hw (f.hom z)
  have bij : Bijective (f.hom.mapOs z) :=
    ConcreteCategory.bijective_of_isIso (f.hom.stalkMap z)
  obtain ⟨a,ha⟩ := bij.2 (X.X.germOs ⊤ z trivial r)
  obtain ⟨b,hb⟩ := (bijective_move f z).2 (atStalk (ingo X u) z)
  have e : atStalk w (f.hom z) = a • b := by
    apply (bijective_move f z).1
    rw [← at_pull, hr, at_smul, LinearMap.map_smulₛₗ, ha, hb]
  rw [e, map_smul, smul_eq_mul] at hL
  change IsUnit (X.X.germOs ⊤ z trivial r)
  rw [← ha]
  exact (IsUnit.of_mul_eq_one _ hL).map _

private lemma primitive_invariant (G : AGp (Sp K))
    (ℓ : Dual K G.ratLie) (v : G.ratLie) (hv : ℓ v = 1) (y : G.alg.X) :
    ∃ L : Dual (G.alg.X.Os y) (fiber G.alg y),
      L (atStalk (G.invariantForm ℓ) y) = 1 := by
  obtain ⟨L,hL⟩ := AGp.Invariant.exists_func G y v
  have e : atStalk (G.invariantForm ℓ) y =
      (stalk G.alg y).gen (AGp.Invariant.gen G y ℓ) := by
    ext : 1
    exact (congrFun (G.rawVal_invariantForm ℓ) y).trans (AGp.Invariant.raw_gen G y ℓ)
  refine ⟨L.comp (stalk G.alg y).gen.symm.toLinearMap, ?_⟩
  change L ((stalk G.alg y).gen.symm _) = 1
  rw [e, LinearEquiv.symm_apply_apply, hL, hv, map_one]

private lemma pull_smul (f : X ⟶ Y) (a : K) (w : (forms Y).E 1) :
    pull f (a • w) = a • pull f w :=
  Cx.ScalarF.linear (P := NΓ K) f.op 1 a w

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms

private abbrev lieDual := Dual K (G s).ratLie
private abbrev invForm := (G s).invariantForm
private abbrev form0 := ingo (U s) (affineOneForm s)
private lemma exists_inv : ∃ ℓ : lieDual s, ℓ ≠ 0 ∧
    pull (j s) (invForm s ℓ) = form0 s := by
  let b := finBasisOfFinrankEq K (G s).ratLie s.ellipticCurve.dim_agp
  let ℓ := b.coord 0
  have hv : ℓ (b 0) = 1 := by simp [ℓ]
  have ne : ℓ ≠ 0 := fun h => zero_ne_one (by simpa only [h, LinearMap.zero_apply] using hv)
  obtain ⟨w,hw⟩ := (toNΓ_bijective (U s) 1).surjective (pull (j s) (invForm s ℓ))
  obtain ⟨r,rfl⟩ := exists_affineOneForm_smul s w
  obtain ⟨a,rfl,ha⟩ := unit s r (common_factor (j s) _
    (primitive_invariant _ ℓ _ hv) _ _ hw.symm)
  refine ⟨a⁻¹ • ℓ, smul_ne_zero (inv_ne_zero ha) ne, ?_⟩
  rw [map_smul, pull_smul, ← hw, toNΓ_smul, inv_smul_smul₀ ha]

private def ell := (exists_inv s).choose
private lemma ell_ne : ell s ≠ 0 := (exists_inv s).choose_spec.1
private abbrev properInvariant := invForm s (ell s)

private lemma pull_inv : pull (j s) (properInvariant s) = form0 s := (exists_inv s).choose_spec.2

private lemma cycle_inv [CharZero K] : (forms s.ellipticCurve.scheme).Cycle (properInvariant s) :=
  (G s).cycle_invariantForm _


/-- The cohomology class of the normalized regular invariant one-form on the
actual smooth proper cubic restricts to the first calibrated affine class. -/
public theorem exists_projective_invariant_restricting_to_affine [Geo.HodgeComparison]
    (σ : K →+* ℂ) {d : Basis (Fin 2) K ((Cell.single (U s)).HD 1)}
    (hd : IsAffineNormalizedBasis s d) :
    ∃ ω : s.cell.HD 1, ω ∈ s.cell.FD 1 1 ∧ Cell.pullD 1 (Cell.singleMap (j s)) ω = d 0 := by
  letI : CharZero K := σ.charZero
  have hm : clas (properInvariant s) ∈ s.cell.FD 1 1 :=
    Bertrand325.projective_closed_form_mem_FD σ s.ellipticCurve.scheme 1 (properInvariant s) (cycle_inv s)
  have hclass := (hd.eq_classes_of_differentials (affineOneForm s) (dx_one_eq s) (dy_one_eq s)).1
  refine ⟨clas (properInvariant s), hm, ?_⟩
  change action s (clas (properInvariant s)) = d 0
  rw [action, clas, SFT.pullD_formsD, Cx.Hom.H_cl _ (cycle_inv s)]
  rw [← pull, pull_inv]
  exact hclass.symm

end OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame

#print axioms OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame.exists_projective_invariant_restricting_to_affine
