module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS
public import OAI.NumberTheory.Transcendence.Deep.Et.Cup

/-!
# Completed comparison isomorphisms and products

`BETZ` and `BET` are the base change maps with source Betti cohomology
over ℤ and ℚ. We give the resulting isomorphisms:
* `BETIsoZ` between Betti cohomology over ℤp and étale integral
  p-adic cohomology;
* `BETIso` between Betti cohomology over ℚp and étale rational
  p-adic cohomology.

Thus even without inverting p, comparison identifies the étale groups
(by definition, limits of étale groups with mod pⁿ coefficients)
with Betti groups computed directly with ℤp coefficients.

Also, all our comparison maps respect products. We use both the
absolute cup product and the cell-level Künneth product (including
for ℤp coefficients).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Deep

section

-- Defeq fences
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx
attribute [local implicit_reducible] SFT.forget

namespace Cell

variable [ArtinKit]
    {K L : Type} [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L]
    (X : Cell (SchFT K)) {Y : Cell (SchFT L)}
    (s : (Sp K).pt ℂ) {t : (Sp L).pt ℂ}
    (p : ℕ) [Fact p.Prime]
    (i : ℤ) {j : ℤ}

def BETIsoZ : X.HB s ℤ_[p] i ≃ₗ[ℤ_[p]] X.ETZ p i :=
  (X.isBaseChange_castB s i ℤ ℤ_[p]).equiv.symm.trans
    (X.isBaseChange_BETZ s p i).equiv

def BETIso : X.HB s ℚ_[p] i ≃ₗ[ℚ_[p]] X.ET p i :=
  (X.isBaseChange_castB s i ℚ ℚ_[p]).equiv.symm.trans
    (X.isBaseChange_BET s p i).equiv

lemma BETIsoZ_castB (x) :
    X.BETIsoZ s p i (X.castB s i ℤ ℤ_[p] x) = X.BETZ s p i x := by
  let e := (X.isBaseChange_castB s i ℤ ℤ_[p]).equiv
  let f := (X.isBaseChange_BETZ s p i).equiv
  change f (e.symm (X.castB s i ℤ ℤ_[p] x)) = _
  exact (congrArg f ((X.isBaseChange_castB s i ℤ ℤ_[p]).equiv_symm_apply x)).trans
    (((X.isBaseChange_BETZ s p i).equiv_tmul 1 x).trans (one_smul _ _))

lemma BETIso_castB (x) :
    X.BETIso s p i (X.castB s i ℚ ℚ_[p] x) = X.BET s p i x := by
  rw [BETIso, LinearEquiv.trans_apply, IsBaseChange.equiv_symm_apply,
    IsBaseChange.equiv_tmul, one_smul]

attribute [irreducible] BETIsoZ BETIso

lemma BETIso_castB_int (x) :
    X.BETIso s p i (X.castB s i ℤ ℚ_[p] x) = (X.etTower p i).toRat (X.BETZ s p i x) := by
  rw [← X.castB_castB s i ℤ ℚ ℚ_[p], BETIso_castB, BET_castB]

lemma BETIso_toRat (x) :
    X.BETIso s p i (X.castB s i ℤ_[p] ℚ_[p] x) =
      (X.etTower p i).toRat (X.BETIsoZ s p i x) := by
  induction x using (X.isBaseChange_castB s i ℤ ℤ_[p]).inductionOn with

  | tmul x => rw [castB_castB, BETIso_castB_int, BETIsoZ_castB]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a x hx => rw [map_smul, LinearMapClass.map_smul_of_tower, hx, map_smul, map_smul]

lemma EB_BETIsoZ (x) (n : ℕ) :
    X.EB s (ZMod (p^n)) i ((X.BETIsoZ s p i x) n) =
      X.castB s i ℤ_[p] (ZMod (p^n)) x := by
  induction x using (X.isBaseChange_castB s i ℤ ℤ_[p]).inductionOn with

  | tmul x => rw [castB_castB, BETIsoZ_castB, EB_BETZ]
  | add x y hx hy =>
    rw [map_add, map_add, ATower.Lim.add_apply, map_add, hx, hy]
  | smul a x hx =>
    rw [map_smul, map_smul, ATower.Lim.smul_apply, EB_smul, hx]

lemma BETIsoZ_eq (x y) :
    X.BETIsoZ s p i x = y ↔
      ∀ n : ℕ, X.EB s (ZMod (p^n)) i (y n) = X.castB s i ℤ_[p] (ZMod (p^n)) x := by
  refine ⟨by rintro rfl; exact EB_BETIsoZ X s p i x, fun h => ATower.Lim.ext fun n => ?_⟩
  exact (ArtinKit.EB X s (p^n) i).1 ((X.EB_BETIsoZ s p i x n).trans (h n).symm)

namespace BETOp
variable {X s p i}
    {op : ∀ (A : Type) [CommRing A], Y.HB t A j →ₗ[A] X.HB s A i}
    {et : (Y.etTower p j).Hom (X.etTower p i)}

lemma isoZ (h : BETOp op et) (x) :
    X.BETIsoZ s p i (op ℤ_[p] x) = et.lim (Y.BETIsoZ t p j x) := by
  induction x using (Y.isBaseChange_castB t j ℤ ℤ_[p]).inductionOn with

  | tmul x => rw [← h.cast, BETIsoZ_castB, BETIsoZ_castB, h.lim]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a x hx => rw [map_smul, map_smul, hx, map_smul, map_smul]

lemma iso (h : BETOp op et) (x) :
    X.BETIso s p i (op ℚ_[p] x) = et.rat (Y.BETIso t p j x) := by
  induction x using (Y.isBaseChange_castB t j ℤ ℚ_[p]).inductionOn with

  | tmul x => rw [← h.cast, BETIso_castB_int, BETIso_castB_int, et.rat_toRat, h.lim]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a x hx => rw [map_smul, map_smul, hx, map_smul, map_smul]

end BETOp

variable {X} {Z : Cell (SchFT K)}

variable {s} in
lemma Along.BETIsoZ_pullB {u : Sp K ⟶ Sp L} (f : Along X Y u)
    (p : ℕ) [Fact p.Prime] (i : ℤ) (h : u.pt s = t) (x) :
    X.BETIsoZ s p i (f.pullB ℤ_[p] i h x) = f.pullETZ p i (Y.BETIsoZ t p i x) :=
  (f.BETOp_pullB p i h).isoZ x

lemma BETIsoZ_pullB (f : X ⟶ Z) (x) :
    X.BETIsoZ s p i (pullB s ℤ_[p] i f x) =
      pullETZX (SFT.forget _) p i f (Z.BETIsoZ s p i x) :=
  (BETOp_pullB s p i f).isoZ x

variable {i} in
lemma BETIsoZ_δB (f : X ⟶ Z) (e : i+1=j) (x) :
    (cone f).BETIsoZ s p j (δB s ℤ_[p] f e x) =
      δETZX (SFT.forget _) p f e (X.BETIsoZ s p i x) :=
  (BETOp_delta s p f e).isoZ x

variable (X) {i} in
lemma BETIsoZ_shiftB {d} (e : d+j=i) (x) :
    X.BETIsoZ s p j (X.shiftB s ℤ_[p] e x) =
      X.shiftETZX (SFT.forget _) p e ((X.shift d).BETIsoZ s p i x) :=
  (X.BETOp_shift s p e).isoZ x

variable {s} in
lemma Along.BETIso_pullB {u : Sp K ⟶ Sp L} (f : Along X Y u)
    (p : ℕ) [Fact p.Prime] (i : ℤ) (h : u.pt s = t) (x) :
    X.BETIso s p i (f.pullB ℚ_[p] i h x) = f.pullET p i (Y.BETIso t p i x) :=
  (f.BETOp_pullB p i h).iso x

lemma BETIso_pullB (f : X ⟶ Z) (x) :
    X.BETIso s p i (pullB s ℚ_[p] i f x) =
      pullETX (SFT.forget _) p i f (Z.BETIso s p i x) :=
  (BETOp_pullB s p i f).iso x

variable {i} in
lemma BETIso_δB (f : X ⟶ Z) (e : i+1=j) (x) :
    (cone f).BETIso s p j (δB s ℚ_[p] f e x) =
      δETX (SFT.forget _) p f e (X.BETIso s p i x) :=
  (BETOp_delta s p f e).iso x

variable (X) {i} in
lemma BETIso_shiftB {d} (e : d+j=i) (x) :
    X.BETIso s p j (X.shiftB s ℚ_[p] e x) =
      X.shiftETX (SFT.forget _) p e ((X.shift d).BETIso s p i x) :=
  (X.BETOp_shift s p e).iso x

end Cell
end

/-! ## Products -/

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
attribute [local irreducible] CxSh.Pairing.onCochains
attribute [local implicit_reducible] SFT.forget

variable {S : Scheme.{0}} {i j k : ℤ}
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {R : Type} [CommRing R]

namespace Arch

lemma cup_relCompare {X : Scheme.{0}} (π : X ⟶ S) (s : S.pt ℂ) (p : A →+ B →+ C) :
    (Et.cup X p).Maps (Betti.sheafPair (π.An s) p)
      (relCompare π s A) (relCompare π s B) (relCompare π s C) := by
  unfold relCompare
  split
  · have h : (Et.coeffCup X p).MapsArrow
        (CxSh.Pairing.const (TopSite (π.An s)) (Cx.single.pairing (zero_add 0) p))
        (.const (rel π s) (.id _)) (.const (rel π s) (.id _)) (.const (rel π s) (.id _)) :=
      ⟨rfl,rfl,fun _ _ _ _ _ _ _ => rfl⟩
    exact h.rg
  · intro i j k h x y
    simp

lemma cup_cmp (s : S.pt ℂ) (p : A →+ B →+ C) :
    (Et.viaCup (SFT.forget S) p).Maps (Betti.theoryViaCup (SFT.anFunctor s) p)
      (cmp s A) (cmp s B) (cmp s C) :=
  fun U => cup_relCompare U.unop.π s p

variable [ZigComparison]

lemma EB_cup (X : SFT S) (s : S.pt ℂ) (p : A →+ B →+ C) (h : i+j=k) (x y) :
    EB X.π s C k ((Et.cup X.X p).H h x y) =
      (Betti.cup (X.pt s) p).H h (EB X.π s A i x) (EB X.π s B j y) := by
  rw [EB_eq X, (cup_relCompare X.π s p).H]
  exact (zig_EB X s x).cup (zig_EB X s y) p h

lemma EB_cupH (X : SFT S) (s : S.pt ℂ) (h : i+j=k) (x y) :
    EB X.π s R k (Et.cupH h x y) = Betti.cupH h (EB X.π s R i x) (EB X.π s R j y) :=
  EB_cup X s (AddMonoidHom.mul : R →+ R →+ R) h x y

end Arch

open MonoidalCategory

namespace Cell

section

attribute [local irreducible] Cell.coh Cell.cohNat

variable [ZigComparison] {X Y : Cell (SFT S)}

lemma EB_cross (s : S.pt ℂ) (p : A →+ B →+ C) (h : i+j=k) (x y) :
    (X ⊗ Y).EB s C k (((Et.viaCup (SFT.forget S) p).cross.cell X Y).H h x y) =
      ((Betti.viaCup (SFT.anFunctor s) p).cross.cell X Y).H h
        (X.EB s A i x) (Y.EB s B j y) := by
  rw [EB_eq]
  erw [(Arch.cup_cmp s p).cross.cell.H]
  exact (X.zig_EB s x).cross (Y.zig_EB s y) p h

lemma EB_crossHet (s : S.pt ℂ) (h : i+j=k) (x y) :
    (X ⊗ Y).EB s R k (crossHet R h x y) =
      crossB s R h (X.EB s R i x) (Y.EB s R j y) :=
  EB_cross s (AddMonoidHom.mul : R →+ R →+ R) h x y

end

-- Private spelling of castB_crossB in Geo.Gauge.Complex.
private lemma cast_cross {X Y : Cell (SFT S)} (s : S.pt ℂ)
    (R D : Type) [CommRing R] [CommRing D] [Algebra R D]
    (h : i+j=k) (x y) :
    (X ⊗ Y).castB s k R D (crossB s R h x y) =
      crossB s D h (X.castB s i R D x) (Y.castB s j R D y) :=
  postS_crossS (SFT.anFunctor s) R (algebraMap R D) h x y

attribute [local instance] addCommGroupForEtTower

variable [ArtinKit] {K : Type} [Field K] [IsAlgClosed K] {X Y : Cell (SchFT K)}
  (s : (Sp K).pt ℂ) (p : ℕ) [Fact p.Prime]

lemma BETIsoZ_crossB (h : i+j=k) (x y) :
    (X ⊗ Y).BETIsoZ s p k (crossB s ℤ_[p] h x y) =
      crossETZ p h (X.BETIsoZ s p i x) (Y.BETIsoZ s p j y) := by
  rw [BETIsoZ_eq]
  intro n
  change (X ⊗ Y).EB _ _ _
    (crossHet (ZMod (p^n)) h ((X.BETIsoZ s p i x) n) ((Y.BETIsoZ s p j y) n)) = _
  rw [EB_crossHet, EB_BETIsoZ, EB_BETIsoZ, cast_cross]

lemma BETZ_crossB (h : i+j=k) (x y) :
    (X ⊗ Y).BETZ s p k (crossB s ℤ h x y) =
      crossETZ p h (X.BETZ s p i x) (Y.BETZ s p j y) := by
  rw [← BETIsoZ_castB, cast_cross, BETIsoZ_crossB, BETIsoZ_castB, BETIsoZ_castB]

omit [ArtinKit] in
private lemma baseChange_inductionOn₂
    {D E M N M' N' : Type*} [CommSemiring D] [CommSemiring E] [Algebra D E]
    [AddCommMonoid M] [Module D M] [AddCommMonoid N] [Module D N]
    [AddCommMonoid M'] [Module D M'] [Module E M'] [IsScalarTower D E M']
    [AddCommMonoid N'] [Module D N'] [Module E N'] [IsScalarTower D E N']
    {cM : M →ₗ[D] M'} {cN : N →ₗ[D] N'} (hM : IsBaseChange E cM) (hN : IsBaseChange E cN)
    (P : M' → N' → Prop)
    (add_left : ∀ x z y, P x y → P z y → P (x + z) y)
    (smul_left : ∀ (a : E) x y, P x y → P (a • x) y)
    (add_right : ∀ x y z, P x y → P x z → P x (y + z))
    (smul_right : ∀ (a : E) x y, P x y → P x (a • y))
    (on_generators : ∀ x y, P (cM x) (cN y)) (x : M') (y : N') : P x y := by
  induction x using hM.inductionOn with
  | add x z hx hz => exact add_left x z y hx hz
  | smul a x hx => exact smul_left a x y hx
  | tmul x =>
    induction y using hN.inductionOn with
    | add y z hy hz => exact add_right (cM x) y z hy hz
    | smul a y hy => exact smul_right a (cM x) y hy
    | tmul y => exact on_generators x y

abbrev BETIsoOfCross (h : i+j=k) (x : X.HB s ℚ_[p] i) (y : Y.HB s ℚ_[p] j) :
    ((X ⊗ Y).etTower p k).Rat :=
  (X ⊗ Y).BETIso s p k (crossB s ℚ_[p] h x y)

abbrev crossOfBETIso (h : i+j=k) (x : X.HB s ℚ_[p] i) (y : Y.HB s ℚ_[p] j) :
    ((X ⊗ Y).etTower p k).Rat :=
  crossET p h (X.BETIso s p i x) (Y.BETIso s p j y)

/-- Compatibility of the rational étale comparison with a Betti cross product. -/
abbrev BETIsoCrossCompatible (h : i+j=k) (x : X.HB s ℚ_[p] i) (y : Y.HB s ℚ_[p] j) : Prop :=
  (X ⊗ Y).BETIso s p k (crossB s ℚ_[p] h x y) =
    crossET p h (X.BETIso s p i x) (Y.BETIso s p j y)

private lemma BETIso_cross_add_left (h : i+j=k) (x z : X.HB s ℚ_[p] i) (y : Y.HB s ℚ_[p] j)
    (hx : BETIsoCrossCompatible s p h x y) (hz : BETIsoCrossCompatible s p h z y) :
    BETIsoCrossCompatible s p h (x + z) y := by
  unfold BETIsoCrossCompatible at hx hz ⊢
  rw [map_add, LinearMap.add_apply, map_add, hx, hz, map_add, map_add, LinearMap.add_apply]

private lemma BETIso_cross_smul_left (h : i+j=k) (a : ℚ_[p]) (x : X.HB s ℚ_[p] i) (y : Y.HB s ℚ_[p] j)
    (hx : BETIsoCrossCompatible s p h x y) : BETIsoCrossCompatible s p h (a • x) y := by
  unfold BETIsoCrossCompatible at hx ⊢
  rw [map_smul, LinearMap.smul_apply, map_smul, hx, map_smul, map_smul, LinearMap.smul_apply]

private lemma BETIso_cross_add_right (h : i+j=k) (x : X.HB s ℚ_[p] i) (y z : Y.HB s ℚ_[p] j)
    (hy : BETIsoCrossCompatible s p h x y) (hz : BETIsoCrossCompatible s p h x z) :
    BETIsoCrossCompatible s p h x (y + z) := by
  unfold BETIsoCrossCompatible at hy hz ⊢
  rw [map_add, map_add, hy, hz, map_add, map_add]

private lemma BETIso_cross_smul_right (h : i+j=k) (a : ℚ_[p]) (x : X.HB s ℚ_[p] i) (y : Y.HB s ℚ_[p] j)
    (hy : BETIsoCrossCompatible s p h x y) : BETIsoCrossCompatible s p h x (a • y) := by
  unfold BETIsoCrossCompatible at hy ⊢
  rw [map_smul, map_smul, hy, map_smul, map_smul]

-- Use the same rational étale tower for each intermediate product.
private def BETIsoCrossAfterCast (h : i+j=k) (x : X.HB s ℤ i) (y : Y.HB s ℤ j) :
    ((X ⊗ Y).etTower p k).Rat :=
  (X ⊗ Y).BETIso s p k ((X ⊗ Y).castB s k ℤ ℚ_[p] (crossB s ℤ h x y))

private def BETIsoCrossTower (h : i+j=k) :
    (X.etTower p i).BiHom (Y.etTower p j) ((X ⊗ Y).etTower p k) :=
  crossEtTowerX (SFT.forget _) p h

private def BETIsoCrossIntegral (h : i+j=k) (x : X.HB s ℤ i) (y : Y.HB s ℤ j) :
    ((X ⊗ Y).etTower p k).Rat :=
  ((X ⊗ Y).etTower p k).toRat ((BETIsoCrossTower (X := X) (Y := Y) p h).lim
    (X.BETZ s p i x) (Y.BETZ s p j y))

private def BETIsoCrossRational (h : i+j=k) (x : X.HB s ℤ i) (y : Y.HB s ℤ j) :
    ((X ⊗ Y).etTower p k).Rat :=
  (BETIsoCrossTower (X := X) (Y := Y) p h).rat
    ((X.etTower p i).toRat (X.BETZ s p i x)) ((Y.etTower p j).toRat (Y.BETZ s p j y))

private lemma BETIso_cross_cast_product (h : i+j=k) (x : X.HB s ℤ i) (y : Y.HB s ℤ j) :
    BETIsoOfCross s p h (X.castB s i ℤ ℚ_[p] x) (Y.castB s j ℤ ℚ_[p] y) =
      BETIsoCrossAfterCast s p h x y :=
  congrArg ((X ⊗ Y).BETIso s p k) (cast_cross s ℤ ℚ_[p] h x y).symm

private lemma BETIso_cross_integral (h : i+j=k) (x : X.HB s ℤ i) (y : Y.HB s ℤ j) :
    BETIsoCrossAfterCast s p h x y = BETIsoCrossIntegral s p h x y :=
  (BETIso_castB_int (X ⊗ Y) s p k (crossB s ℤ h x y)).trans
    (congrArg ((X ⊗ Y).etTower p k).toRat (BETZ_crossB s p h x y))

private lemma BETIso_cross_rationalize (h : i+j=k) (x : X.HB s ℤ i) (y : Y.HB s ℤ j) :
    BETIsoCrossIntegral s p h x y = BETIsoCrossRational s p h x y :=
  ((BETIsoCrossTower (X := X) (Y := Y) p h).rat_toRat (X.BETZ s p i x) (Y.BETZ s p j y)).symm

private lemma BETIso_cross_cast_inputs (h : i+j=k) (x : X.HB s ℤ i) (y : Y.HB s ℤ j) :
    BETIsoCrossRational s p h x y =
      crossOfBETIso s p h (X.castB s i ℤ ℚ_[p] x) (Y.castB s j ℤ ℚ_[p] y) :=
  congrArg₂ (fun a b => crossET (A := X) (B := Y) p h a b)
    (BETIso_castB_int X s p i x).symm (BETIso_castB_int Y s p j y).symm

private lemma BETIso_cross_on_castB (h : i+j=k) (x : X.HB s ℤ i) (y : Y.HB s ℤ j) :
    BETIsoCrossCompatible s p h (X.castB s i ℤ ℚ_[p] x) (Y.castB s j ℤ ℚ_[p] y) :=
  (BETIso_cross_cast_product s p h x y).trans
    ((BETIso_cross_integral s p h x y).trans
      ((BETIso_cross_rationalize s p h x y).trans (BETIso_cross_cast_inputs s p h x y)))

lemma BETIso_crossB (h : i+j=k) (x : X.HB s ℚ_[p] i) (y : Y.HB s ℚ_[p] j) :
    BETIsoCrossCompatible (X := X) (Y := Y) s p h x y :=
  baseChange_inductionOn₂ (X.isBaseChange_castB s i ℤ ℚ_[p])
    (Y.isBaseChange_castB s j ℤ ℚ_[p]) (BETIsoCrossCompatible (X := X) (Y := Y) s p h)
    (BETIso_cross_add_left s p h) (BETIso_cross_smul_left s p h)
    (BETIso_cross_add_right s p h) (BETIso_cross_smul_right s p h)
    (BETIso_cross_on_castB s p h) x y

private abbrev BETOfCross (h : i+j=k) (x : X.HB s ℚ i) (y : Y.HB s ℚ j) :
    ((X ⊗ Y).etTower p k).Rat :=
  (X ⊗ Y).BET s p k (crossB s ℚ h x y)

private abbrev crossOfBET (h : i+j=k) (x : X.HB s ℚ i) (y : Y.HB s ℚ j) :
    ((X ⊗ Y).etTower p k).Rat :=
  crossET p h (X.BET s p i x) (Y.BET s p j y)

private lemma BET_cross_cast_product (h : i+j=k) (x : X.HB s ℚ i) (y : Y.HB s ℚ j) :
    BETOfCross s p h x y =
      BETIsoOfCross s p h (X.castB s i ℚ ℚ_[p] x) (Y.castB s j ℚ ℚ_[p] y) :=
  (BETIso_castB (X ⊗ Y) s p k (crossB s ℚ h x y)).symm.trans
    (congrArg ((X ⊗ Y).BETIso s p k) (cast_cross s ℚ ℚ_[p] h x y))

private lemma BET_cross_between_casts (h : i+j=k) (x : X.HB s ℚ i) (y : Y.HB s ℚ j) :
    BETIsoOfCross s p h (X.castB s i ℚ ℚ_[p] x) (Y.castB s j ℚ ℚ_[p] y) =
      crossOfBETIso s p h (X.castB s i ℚ ℚ_[p] x) (Y.castB s j ℚ ℚ_[p] y) :=
  BETIso_crossB s p h (X.castB s i ℚ ℚ_[p] x) (Y.castB s j ℚ ℚ_[p] y)

private lemma BET_cross_cast_inputs (h : i+j=k) (x : X.HB s ℚ i) (y : Y.HB s ℚ j) :
    crossOfBETIso s p h (X.castB s i ℚ ℚ_[p] x) (Y.castB s j ℚ ℚ_[p] y) =
      crossOfBET s p h x y :=
  congrArg₂ (fun a b => crossET (A := X) (B := Y) p h a b)
    (BETIso_castB X s p i x) (BETIso_castB Y s p j y)

private lemma BET_cross_named (h : i+j=k) (x : X.HB s ℚ i) (y : Y.HB s ℚ j) :
    BETOfCross s p h x y = crossOfBET s p h x y :=
  (BET_cross_cast_product s p h x y).trans
    ((BET_cross_between_casts s p h x y).trans (BET_cross_cast_inputs s p h x y))

lemma BET_crossB (h : i+j=k) (x y) :
    (X ⊗ Y).BET s p k (crossB s ℚ h x y) =
      crossET p h (X.BET s p i x) (Y.BET s p j y) :=
  BET_cross_named s p h x y

end Cell

/-! ## Single-scheme formulations -/

namespace Arch

open Cell (single singleB singleETZX singleETX)

attribute [local instance] Cell.addCommGroupForEtTower

variable [ArtinKit]
    {K L : Type} [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L]
    (X : SchFT K) (s : (Sp K).pt ℂ)
    (p : ℕ) [Fact p.Prime]

def BETIsoZ (i : ℤ) :
    Betti.cohom ℤ_[p] (X.pt s) i ≃ₗ[ℤ_[p]] Et.cohomZ X.X p i :=
  (singleB s ℤ_[p] i X).symm.trans (((single X).BETIsoZ s p i).trans
    (singleETZX (SFT.forget _) p i X))

def BETIso (i : ℤ) :
    Betti.cohom ℚ_[p] (X.pt s) i ≃ₗ[ℚ_[p]] Et.cohomQ X.X p i :=
  (singleB s ℚ_[p] i X).symm.trans (((single X).BETIso s p i).trans
    (singleETX (SFT.forget _) p i X))

lemma BETIsoZ_singleB (i : ℤ) (x) :
    BETIsoZ X s p i (singleB s ℤ_[p] i X x) =
      singleETZX (SFT.forget _) p i X ((single X).BETIsoZ s p i x) := by
  rw [BETIsoZ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; rfl

lemma BETIso_singleB (i : ℤ) (x) :
    BETIso X s p i (singleB s ℚ_[p] i X x) =
      singleETX (SFT.forget _) p i X ((single X).BETIso s p i x) := by
  rw [BETIso, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; rfl

attribute [irreducible] BETIsoZ BETIso

omit [ArtinKit] [IsAlgClosed K] in
private lemma extend_singleB (R D : Type) [CommRing R] [CommRing D] [Algebra R D]
    (i : ℤ) (x) :
    Betti.extendH R D _ i (singleB s R i X x) =
      singleB s D i X ((single X).castB s i R D x) :=
  (Cell.singleS_postS (SFT.anFunctor s) R (algebraMap R D).toAddMonoidHom x).symm

lemma BETIso_toRat (i : ℤ) (x) :
    BETIso X s p i (Betti.extendH ℤ_[p] ℚ_[p] _ i x) =
      (Et.tower X.X p i).toRat (BETIsoZ X s p i x) := by
  obtain ⟨x,rfl⟩ := (singleB s ℤ_[p] i X).surjective x
  rw [extend_singleB, BETIso_singleB, BETIsoZ_singleB,
    Cell.BETIso_toRat, Cell.singleETX_apply, ATower.Hom.rat_toRat]
  rfl

lemma EB_BETIsoZ (i : ℤ) (x) (n : ℕ) :
    EB X.π s (ZMod (p^n)) i ((BETIsoZ X s p i x) n) =
      Betti.extendH ℤ_[p] (ZMod (p^n)) _ i x := by
  obtain ⟨x,rfl⟩ := (singleB s ℤ_[p] i X).surjective x
  rw [BETIsoZ_singleB, extend_singleB]
  change EB _ _ _ _ (Cell.singleEX (SFT.forget _) (ZMod (p^n)) i X
    (((single X).BETIsoZ s p i x) n)) = _
  rw [Cell.EB_singleEX, Cell.EB_BETIsoZ]

lemma BETIsoZ_eq (i : ℤ) (x y) :
    BETIsoZ X s p i x = y ↔
      ∀ n : ℕ, EB X.π s (ZMod (p^n)) i (y n) =
        Betti.extendH ℤ_[p] (ZMod (p^n)) _ i x := by
  refine ⟨by rintro rfl; exact EB_BETIsoZ X s p i x, fun h => ATower.Lim.ext fun n => ?_⟩
  exact (bijective_EB X s (p^n) i).1 ((EB_BETIsoZ X s p i x n).trans (h n).symm)

private lemma exists_from_integral (x : Betti.cohom ℚ_[p] (X.pt s) i) :
    ∃ r : ℚ_[p], ∃ y, x = r • Betti.extendH ℤ_[p] ℚ_[p] _ i y := by
  obtain ⟨r,y,e⟩ := (Et.tower X.X p i).exists_smul_toRat (BETIso X s p i x)
  obtain ⟨y,rfl⟩ := (BETIsoZ X s p i).surjective y
  rw [← BETIso_toRat, ← map_smul] at e
  exact ⟨r,y,(BETIso X s p i).injective e⟩

section

variable (Y : SchFT L) {s} {t : (Sp L).pt ℂ}

lemma BETIsoZ_square (g : X.X ⟶ Y.X) (c : C(X.pt s, Y.pt t))
    (h : ∀ x, g.pt x.val = (c x).val) (x) :
    BETIsoZ X s p i (Betti.pullH ℤ_[p] c i x) =
      Et.pullZ p i g (BETIsoZ Y t p i x) := by
  rw [BETIsoZ_eq]
  intro n
  rw [Betti.extendH_pullH]
  exact (EB_square X Y g c h ((BETIsoZ Y t p i x) n)).trans
    (congrArg _ (EB_BETIsoZ Y t p i x n))

lemma BETIso_square (g : X.X ⟶ Y.X) (c : C(X.pt s, Y.pt t))
    (h : ∀ x, g.pt x.val = (c x).val) (x) :
    BETIso X s p i (Betti.pullH ℚ_[p] c i x) =
      Et.pullQ p i g (BETIso Y t p i x) := by
  obtain ⟨r,x,rfl⟩ := exists_from_integral Y t p x
  simp only [map_smul]
  rw [← Betti.extendH_pullH, BETIso_toRat, BETIso_toRat,
    BETIsoZ_square X p Y g c h, Et.pullQ, ATower.Hom.rat_toRat]

end

variable {X} in
lemma BETIsoZ_pullH {Y : SchFT K} (f : X ⟶ Y) (x) :
    BETIsoZ X s p i (Betti.pullH ℤ_[p] (f.an s) i x) =
      Et.pullZ p i f.hom (BETIsoZ Y s p i x) :=
  BETIsoZ_square X p Y f.hom (f.an s) (fun _ => rfl) x

variable {X} in
lemma BETIso_pullH {Y : SchFT K} (f : X ⟶ Y) (x) :
    BETIso X s p i (Betti.pullH ℚ_[p] (f.an s) i x) =
      Et.pullQ p i f.hom (BETIso Y s p i x) :=
  BETIso_square X p Y f.hom (f.an s) (fun _ => rfl) x

lemma BETIsoZ_cupH (h : i+j=k) (x y) :
    BETIsoZ X s p k (Betti.cupH h x y) =
      Et.cupZ p h (BETIsoZ X s p i x) (BETIsoZ X s p j y) := by
  rw [BETIsoZ_eq]
  intro n
  change EB _ _ _ _ (Et.cupH h ((BETIsoZ X s p i x) n) ((BETIsoZ X s p j y) n)) = _
  rw [EB_cupH X, EB_BETIsoZ, EB_BETIsoZ, Betti.extendH_cupH]

lemma BETIso_cupH (h : i+j=k) (x y) :
    BETIso X s p k (Betti.cupH h x y) =
      Et.cupQ p h (BETIso X s p i x) (BETIso X s p j y) := by
  obtain ⟨r,x,rfl⟩ := exists_from_integral X s p x
  obtain ⟨t,y,rfl⟩ := exists_from_integral X s p y
  simp only [map_smul, LinearMap.smul_apply]
  rw [← Betti.extendH_cupH, BETIso_toRat, BETIso_toRat, BETIso_toRat,
    BETIsoZ_cupH, Et.cupQ, ATower.BiHom.rat_toRat]

lemma BETIsoZ_constClass (x) :
    BETIsoZ X s p 0 (Betti.constClass _ x) =
      (Et.constTower X.X p).lim (ATower.baseLift p x) := by
  rw [BETIsoZ_eq]
  intro n
  rw [ATower.Hom.lim_apply, Et.constTower_f, EB_constClass X, Betti.extendH_constClass]
  rfl

lemma BETIso_constClass_one :
    BETIso X s p 0 (Betti.constClass _ 1) =
      (Et.constTower X.X p).rat ((ATower.base p).toRat (ATower.baseLift p 1)) := by
  rw [ATower.Hom.rat_toRat, ← BETIsoZ_constClass X s p, ← BETIso_toRat,
    Betti.extendH_constClass, map_one (algebraMap ℤ_[p] ℚ_[p])]

end Arch
end OAI.NumberTheory.Transcendence
