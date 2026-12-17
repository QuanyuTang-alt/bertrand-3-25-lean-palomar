module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightComparison
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-!
# Weight bounds

Consequences of `Mixed`. Here we also spell out the usual Leray
criterion on a smooth open in a good pair. In particular smooth projective
cohomology in degree i is pure of weight i.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Deligne

namespace Deligne.WObj

lemma range_inc_H (X : WObj) (i m : ℤ) (x) :
    x ∈ Set.range ((X.inc m).H i) ↔
      ∃ y, X.tot.Cycle y ∧ X.tot.cl y = x ∧ y ∈ X.S m i := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨y,hy,rfl⟩ := (X.W m).cl_surj z
    exact ⟨_, hy.map _, ((X.inc m).H_cl hy).symm, X.mem_S_inc m y⟩
  · rintro ⟨_,hy,rfl,y,rfl⟩
    refine ⟨_, (X.inc m).H_cl ?_⟩
    apply X.inj m (i+1)
    rw [map_zero, ← (X.inc m).comm]; exact hy

lemma range_dec (X : WObj) (i w : ℤ) (x) :
    x ∈ Set.range ((X.dec.inc w).H i) ↔ x ∈ Set.range ((X.inc (w-i)).H i) := by
  rw [range_inc_H, range_inc_H]
  refine exists_congr fun y => and_congr_right fun hy => and_congr_right fun _ => ?_
  rw [mem_dec_S]
  have : X.tot.Cycle y := hy
  rw [this.d_zero, and_iff_left (AddSubgroup.zero_mem _)]

end Deligne.WObj

attribute [local irreducible]
  Geom.leray
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
attribute [local implicit_reducible] SnPair.openF

namespace Geom
variable {S : Site} {T : Site}

/-- Leray weight criterion: after Leray identification, the class
comes from τ ≤ w-i on derived pushforward. -/
def LerayWeight (f : Geom S T) (A : CxSh S) (i w : ℤ) (x : A.Rsections.H i) : Prop :=
  (f.leray A).H i x ∈ Set.range ((((f.Rpush A).truncLE (w-i)).ι.rg).H i)

variable {A : CxSh S} {i w : ℤ}

lemma LerayWeight.eq_zero {f : Geom S T} (h : A.IsGE 0) (hw : w < i)
    {x} (hx : f.LerayWeight A i w x) : x = 0 := by
  have : Subsingleton ((((f.Rpush A).truncLE (w-i)).cx.Rsections).E i) :=
    (CxSh.WFil.positive_trunc (h.Rpush f)).Rfil.bot _ (by omega) i
  obtain ⟨y,hy⟩ := hx
  apply (f.leray_qiso ⟨_, h⟩ i).injective
  rw [← hy, Subsingleton.elim y 0, map_zero, map_zero]

lemma lerayWeight_id (h : A.BoundedBelow) (h' : A.IsLE (w-i)) (x) :
    (Geom.id S).LerayWeight A i w x := by
  let f := Geom.id S
  let g := f.Radjoint (CxSh.Arrow.id A) rfl
  let l := CxSh.truncLE.lift g h'
  have e : (((f.Rpush A).truncLE (w-i)).ι).comp l = g := rfl
  have m := f.leray_Radjoint_H h (CxSh.Arrow.id A) rfl i x
  rw [CxSh.Arrow.rg_id, Cx.Hom.id_H] at m
  refine ⟨l.rg.H i x, ?_⟩
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp, e]
  exact m.symm

end Geom

lemma Sites.Map.through_weightTest {J : Type*} [Category* J]
    {S : Sites J} {T : Sites J} (f : S.Map T) (A : Coeffs S) (B : J) (i w : ℤ)
    (x : (A.Rsections.obj (op B)).H i) :
    x ∈ FilTest.through (((f.weightTest A).via.app (op B)).H i)
      ((((f.weightTest A).inc w).app (op B)).H i) ↔
      ((f.weightTest A).via.app (op B)).H i x ∈
        Set.range ((((f.weights A).obj (op B)).inc (w-i)).H i) := by
  let W := (f.weights A).obj (op B)
  let y := ((f.weightTest A).via.app (op B)).H i x
  have hRange : x ∈ FilTest.through (((f.weightTest A).via.app (op B)).H i)
      ((((f.weightTest A).inc w).app (op B)).H i) ↔
      y ∈ Set.range ((W.dec.inc w).H i) := Iff.rfl
  exact hRange.trans (W.range_dec i w y)

lemma Sites.Map.through_weightTest_of_eq {J : Type*} [Category* J]
    {S : Sites J} {T : Sites J} (f : S.Map T) (A : Coeffs S) (B : J) (i w : ℤ)
    (test : FilTest A.Rsections) (equal : test = f.weightTest A)
    (x : (A.Rsections.obj (op B)).H i) :
    x ∈ FilTest.through ((test.via.app (op B)).H i) (((test.inc w).app (op B)).H i) ↔
      ((f.weightTest A).via.app (op B)).H i x ∈
        Set.range ((((f.weights A).obj (op B)).inc (w-i)).H i) := by
  subst test
  exact f.through_weightTest A B i w x

private lemma Sites.Map.through_weightTest_eq_zero {J : Type*} [Category* J]
    {S : Sites J} {T : Sites J} (f : S.Map T) (A : Coeffs S) (B : J) (i w : ℤ)
    (h : ∀ a, (A.obj a).IsGE 0) (hw : w < i) (x : (A.Rsections.obj (op B)).H i)
    (hx : ((f.weightTest A).via.app (op B)).H i x ∈
      Set.range ((((f.weights A).obj (op B)).inc (w-i)).H i)) : x = 0 := by
  let W := (f.weights A).obj (op B)
  haveI : Subsingleton ((W.W (w-i)).E i) := (f.weights_positive A h (op B)).bot _ (by omega) i
  obtain ⟨y,hy⟩ := hx
  have he : ((f.weightTest A).via.app (op B)).H i x = 0 := by
    rw [← hy, Subsingleton.elim y 0, map_zero]
  exact (map_eq_zero_iff _ (f.weightTest_qiso A (fun a => ⟨0, h a⟩) (op B) i).injective).mp he

universe u v

private structure LerayWeightData (C : Cx) where
  filtered : WObj
  via : C ⟶ filtered.tot

private def LerayWeightData.mem {C : Cx} (D : LerayWeightData C) (i w : ℤ) (x : C.H i) : Prop :=
  D.via.H i x ∈ Set.range ((D.filtered.inc (w-i)).H i)

private lemma LerayWeightData.ext' {C : Cx} {D E : LerayWeightData C}
    (hW : D.filtered = E.filtered) (hV : HEq D.via E.via) : D = E := by
  cases D with
  | mk D φ =>
    cases E with
    | mk E ψ =>
      dsimp only at hW hV
      cases hW
      cases hV
      rfl

private noncomputable def Geom.lerayWeightData {S T : Site.{u}} (f : Geom S T) (A : CxSh.{u,v} S) :
    LerayWeightData A.Rsections :=
  ⟨CxSh.Rfil (CxSh.WFil.trunc (f.Rpush A)), f.leray A⟩

private lemma Geom.lerayWeightData_mem {S T : Site.{u}} (f : Geom S T) (A : CxSh.{u,v} S)
    (i w : ℤ) (x : A.Rsections.H i) :
    (f.lerayWeightData A).mem i w x ↔ f.LerayWeight A i w x :=
  Iff.rfl

private noncomputable def Sites.Map.lerayWeightData {J : Type*} [Category* J]
    {S : Sites.{u} J} {T : Sites.{u} J} (f : S.Map T) (A : Coeffs.{u,v} S) (B : J) :
    LerayWeightData (A.obj B).Rsections :=
  ⟨(f.weights A).obj (op B), (f.leray A).app (op B)⟩

private lemma Sites.Map.lerayWeightData_app {J : Type*} [Category* J]
    {S : Sites.{u} J} {T : Sites.{u} J} (f : S.Map T) (A : Coeffs.{u,v} S) (B : J) :
    f.lerayWeightData A B = (f.app B).lerayWeightData (A.obj B) := by
  apply LerayWeightData.ext'
  · exact Coeffs.Rfil_obj (Coeffs.WFil.trunc (f.Rpush A)) (op B)
  · exact heq_of_eq (f.leray_app A (op B))

private lemma Sites.Map.weightTest_lerayWeight {J : Type*} [Category* J]
    {S : Sites.{u} J} {T : Sites.{u} J} (f : S.Map T) (A : Coeffs.{u,v} S) (B : J) (i w : ℤ)
    (x : (A.Rsections.obj (op B)).H i) :
    ((f.weightTest A).via.app (op B)).H i x ∈
        Set.range ((((f.weights A).obj (op B)).inc (w-i)).H i) ↔
      (f.app B).LerayWeight (A.obj B) i w x :=
  (Iff.of_eq (congrArg (fun D => D.mem i w x) (f.lerayWeightData_app A B))).trans
    ((f.app B).lerayWeightData_mem (A.obj B) i w x)

namespace Cell
open Geo

variable [Mixed] {K : Type} [Field K] (s : K →+* ℂ)

section Basis
variable {k : Type} [Field k] (σ : k →+* ℂ) (i w : ℤ)
include σ

lemma sn_single_mem_W (B : SNC K)
    {x} {z} (h : Betti.ClassZig (singleB (Sp.pt s) k i B.U x) z) :
    type_of% ((sn_single_mem_W_test s σ i w B h).trans
      (((anSites s).preMap (snOpen _)).through_weightTest_of_eq
        (((anSites s).constants k).pre (SnPair.openF _)) B i w (basisWeight s k) rfl z)) :=
  (sn_single_mem_W_test s σ i w B h).trans
    (((anSites s).preMap (snOpen _)).through_weightTest_of_eq
      (((anSites s).constants k).pre (SnPair.openF _)) B i w (basisWeight s k) rfl z)

end Basis

private lemma sn_W_bot_of_embedding {k : Type} [Field k] (σ : k →+* ℂ) {i w : ℤ}
    (B : SNC K) (h : w < i) :
    (single B.U).W s k i w = ⊥ := by
  apply bot_unique
  intro x hx
  have hz := ZigComparison.zigs (single B.U) (Sp.pt s) k i
  have hw := (sn_single_mem_W s σ i w B
    ((zig_single_iff B.U x _).mp (hz.zig_betSh x))).mp hx
  rw [Submodule.mem_bot]
  apply hz.bijective_betSh.injective
  rw [map_zero]
  exact (map_eq_zero_iff _
    (Cx.iso_qiso (cohSingleIso ((SFT.anFunctor (Sp.pt s)).op ⋙ Betti.sheafTheory k) B.U) i).injective).mp
      (((anSites s).preMap (snOpen _)).through_weightTest_eq_zero
        (((anSites s).constants k).pre (SnPair.openF _)) B i w
        (fun _ _ => Cx.single.isGE) h _ hw)

private lemma projective_W_top_of_embedding {k : Type} [Field k] (σ : k →+* ℂ) {i w : ℤ}
    (A : SchFT K) [Smooth A.π] [IsProjective A.π] (h : i ≤ w) :
    (single A).W s k i w = ⊤ := by
  apply top_unique
  intro x _
  apply (sn_single_mem_W s σ i w (SnPair.compact A)
    ((zig_single_iff A x _).mp ((ZigComparison.zigs (single A) _ k i).zig_betSh x))).mpr
  let y := (cohSingleIso ((SFT.anFunctor (Sp.pt s)).op ⋙ Betti.sheafTheory k) A).hom.H i
    ((single A).betSh (SFT.anFunctor (Sp.pt s)) k i x)
  have hL : ((anSites s).map (𝟙 A)).LerayWeight (((anSites s).constants k).obj A) i w y := by
    rw [Sites.map_id]
    exact Geom.lerayWeight_id ⟨0, fun _ => Cx.single.isGE⟩
      (fun _ j hj => Cx.single.isLE j (by omega)) _
  exact (((anSites s).preMap (snOpen _)).weightTest_lerayWeight
    (((anSites s).constants k).pre (SnPair.openF _)) (SnPair.compact A) i w y).mpr hL

variable (k : Type) [Field k] [CharZero k] {i w : ℤ}

lemma sn_W_bot (B : SNC K) (h : w < i) :
    (single B.U).W s k i w = ⊥ :=
  ((single B.U).W_bot_iff_rat k s i w).mpr (sn_W_bot_of_embedding s (algebraMap ℚ ℂ) B h)

lemma projective_W_bot (A : SchFT K) [Smooth A.π] [IsProjective A.π] (h : w < i) :
    (single A).W s k i w = ⊥ :=
  sn_W_bot s k (SnPair.compact A) h

lemma projective_W_top (A : SchFT K) [Smooth A.π] [IsProjective A.π] (h : i ≤ w) :
    (single A).W s k i w = ⊤ :=
  ((single A).W_top_iff_rat k s i w).mpr
    (projective_W_top_of_embedding s (algebraMap ℚ ℂ) A h)

lemma qp_W_bot [Resolution] (A : SchFT K) [Smooth A.π] [IsQuasiProjective A.π]
    (h : w < i) : (single A).W s k i w = ⊥ :=
  letI : CharZero K := s.charZero
  by obtain ⟨B, rfl, _⟩ := SnPair.compactify A
     exact sn_W_bot s k B h

lemma affine_W_bot [Resolution] (A : SchFT K) [Smooth A.π] [IsAffine A.X]
    (h : w < i) : (single A).W s k i w = ⊥ :=
  letI : CharZero K := s.charZero
  by obtain ⟨B, rfl, _⟩ := SnPair.compactify_affine A
     exact sn_W_bot s k B h

end Cell

namespace Groups.IsOpposed

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W F G : ℤ → Submodule ℂ V} {p q w : ℤ}

lemma W_bot_of_FG_top (h : IsOpposed W F G) (hf : F p = ⊤) (hg : G q = ⊤)
    (hw : w < p + q) : W w = ⊥ := by
  obtain ⟨n,hn⟩ := h.botW
  rcases le_total w n with hn'|hn'
  · exact bot_unique ((h.monoW hn').trans_eq hn)
  induction w, hn' using Int.leInduction with
  | base => exact hn
  | succ w _ ih =>
    have d := h.disjoint (w+1) p (w+1+1-p) (by omega)
    rw [hf, show G (w+1+1-p) = ⊤ from top_unique (hg ▸ h.antiG (show w+1+1-p ≤ q by omega)),
        add_sub_cancel_right, ih (by omega)] at d
    simpa using d

lemma W_top_of_FG_bot (h : IsOpposed W F G) (hf : F p = ⊥) (hg : G q = ⊥)
    (hw : p + q - 2 ≤ w) : W w = ⊤ := by
  obtain ⟨n,hn⟩ := h.topW
  rcases le_total n w with hn'|hn'
  · exact top_unique (hn ▸ h.monoW hn')
  induction w, hn' using Int.leInductionDown with
  | base => exact hn
  | pred w _ ih =>
    have d := h.spanning w p (w+1-p) (by omega)
    rw [hf, show G (w+1-p) = ⊥ from bot_unique (hg ▸ h.antiG (show q ≤ w+1-p by omega)), ih (by omega)] at d
    simpa using d

end Groups.IsOpposed

namespace Cell
open Geo

variable [Mixed] {K : Type} [Field K]
    (X : Cell (SchFT K)) (s : K →+* ℂ) (k : Type) [Field k] [CharZero k]

lemma W_bot_of_neg (i : ℤ) {w : ℤ} (hw : w < 0) : X.W s k i w = ⊥ := by
  rw [W_bot_iff_rat, ← W_bot_iff_rat ℂ]
  have hf := X.F_eq_top s i le_rfl
  apply (X.isOpposed s i).W_bot_of_FG_top (q := 0) hf _ (by omega)
  rw [barF, hf, Submodule.comap_top]

lemma W_top_of_amp (i w m : ℤ) (h : ∀ a, i - X.deg a ≤ m) (hw : 2*m ≤ w) :
    X.W s k i w = ⊤ := by
  rw [W_top_iff_rat, ← W_top_iff_rat ℂ]
  have hf : X.F s i (m+1) = ⊥ := X.F_eq_bot_of_lt _ _ (fun a => by specialize h a; omega)
  apply (X.isOpposed s i).W_top_of_FG_bot (q := m+1) hf _ (by omega)
  rw [barF, hf, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr
    (Function.LeftInverse.injective (X.barB_barB s i))]

end Cell
end OAI.NumberTheory.Transcendence
