module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLog
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Integrators

/-!
# Mixed Hodge theory assembly

Use integrators of two kinds:

* The one computing our cohomology (extend; cell).
* The error of extension descent at a good pair. Since unfiltered descent
  holds and we have strictness for this integrator too, we also have
  descent for the filtrations!
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite Function AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Deligne Analytic

variable {K : Type} [Field K]

namespace Deligne

variable {A B : (SNC K)ᵒᵖ ⥤ Cx}

lemma descent_of_strict (a : Cx.NatX A B)
    (h : ∀ Y n, Injective ((Integrator.error Y).hmap a n))
    (hB : (unit B).Qiso) :
    (unit A).Qiso := by
  intro Y
  refine (Integrator.error_acyclic Y.unop).mp fun n => ⟨fun _ _ => h Y.unop n ?_⟩
  exact ((Integrator.error_acyclic Y.unop).mpr (hB Y) n).elim ..

lemma descent_of_qiso {a : Cx.NatX A B} (ha : a.Qiso) (hA : (unit A).Qiso) :
    (unit B).Qiso := by
  intro Y
  apply (ha Y).cancel_right
  rw [← Cx.NatX.comp_app, ← unit_naturality]
  exact (extendMap_qiso ha _).comp (hA Y)

end Deligne

namespace Geo

open DiffSpace
attribute [local irreducible]
  derived sections into
  derivedF DiffSpace.sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar compareMap
  SnPair.holSpace SnPair.Hom.holMap SnPair.holScalar
  SnPair.holCompare SnPair.holJ SnPair.holForget
  toHol MixedLog.conjugate
  CxSh.god CxSh.sectionCx CxSh.Hom.rg CxSh.Arrow.rg
  snTest
  Deligne.extend extendMap fullUnit unit
  Cell.coh Cell.cohNat

attribute [local semireducible] holExt holFil holUnit holFilUnit holFilInc
attribute [local implicit_reducible] holExt holFil SnPair.openF

variable (s : K →+* ℂ)

namespace MixedAssembly

lemma inj [AnalyticFiltered] [LogPurity] (I : Integrator (SNC K)ᵒᵖ) (p n) :
    Injective (I.hmap ((LogHolOpen s).comp (LogHolinc s p)) n) := by
  rw [I.hmap_comp]
  exact (I.qiso (qiso_LogHolOpen s) n).1.comp ((MixedLog.outcome s I).inj_F p n)

end MixedAssembly

namespace MixedAssembly

lemma leray : (basisWeight s ℂ).via.Qiso :=
  snTest_qiso _ (fun _ => ⟨0,fun _ => Cx.single.isGE⟩)

variable [AnalyticFiltered]

lemma betti : (fullUnit (anGod s ℂ)).Qiso := by
  have h : (restrictMap (toHol s)).Qiso := fun Y => qiso_toHol s Y.unop.U
  intro X
  apply (extendMap_qiso h X).cancel_left
  rw [← Cx.NatX.comp_app, fullUnit_naturality]
  exact qiso_holVia s X

lemma via : (weightTest s ℂ).via.Qiso :=
  fun X => (extendMap_qiso (leray s) X).comp (betti s X)

lemma weight [LogPurity] (w) :
    (unit ((basisWeight s ℂ).level w)).Qiso := by
  refine descent_of_strict _ (fun Y => (MixedLog.outcome s (Integrator.error Y)).inj_W w)
    (descent_of_qiso (leray s) ?_)
  rw [← restrict_fullUnit]
  exact fun _ => betti s _

attribute [local irreducible] Cell.betSh Cx.Hom.H

variable (X : Cell (SchFT K)) (n : ℤ)

abbrev I (X : Cell (SchFT K)) : Integrator.{0} (SNC K)ᵒᵖ :=
  (Integrator.cell X).extended

local notation "cast" => X.betSh (SFT.anFunctor (Sp.pt s)) ℂ n

abbrev weightSections := ((anSites s).constants ℂ).Rsections

omit [AnalyticFiltered] in
private lemma const_pre_eq {J L : Type*} [Category* J] [Category* L]
    (S : Sites J) (f : L ⥤ J) (A : Cx) :
    (Coeffs.const S A).pre f = Coeffs.const (S.pre f) A :=
  rfl

omit [AnalyticFiltered] in
lemma weightSections_eq_anGod : weightSections s = anGod s ℂ :=
  (congrArg (fun A : Coeffs (anSites s) => A.Rsections)
    (const_pre_eq topSites (SFT.anFunctor (Sp.pt s)) (Cx.single 0 ℂ)).symm).trans
    (Coeffs.Rsections_pre (Betti.constantCoeffs ℂ) (SFT.anFunctor (Sp.pt s)))

lemma betti_weight : (fullUnit (weightSections s)).Qiso :=
  (congrArg (fun A => (fullUnit A).Qiso) (weightSections_eq_anGod s)).mpr (betti s)

def e :
    X.HB (Sp.pt s) ℂ n ≃+ (I X).H n (restrictBasis (weightSections s)) :=
  (ZigComparison.zigs X (Sp.pt s) ℂ n).equiv.trans
    (AddEquiv.ofBijective ((X.cohNat (fullUnit (weightSections s))).H n)
      (X.qiso_cohNat (fun _ => betti_weight s _) n))

omit [AnalyticFiltered] in
private def ExtendedMember {P : (SchFT K)ᵒᵖ ⥤ Cx.{0}}
    (T : FilTest (restrictBasis P)) (w : ℤ) (z : (X.coh P).H n) : Prop :=
  z ∈ FilTest.onCoh (P := P) (FilTest.extended (P := P) T) X n w

omit [AnalyticFiltered] in
private lemma mem_extended_iff {P : (SchFT K)ᵒᵖ ⥤ Cx.{0}}
    (T : FilTest (restrictBasis P)) (w : ℤ) (z : (X.coh P).H n) :
    ExtendedMember X n T w z ↔
      ∃ y, (I X).hmap (T.inc w) n y =
        (I X).hmap T.via n ((X.cohNat (fullUnit P)).H n z) := by
  change z ∈ FilTest.through
    ((X.cohNat ((extendMap T.via).comp (fullUnit P))).H n)
    ((I X).hmap (T.inc w) n) ↔ _
  refine FilTest.mem_through.trans ?_
  rw [Cell.cohNat_comp, Cx.Hom.comp_H]
  exact exists_congr fun _ => eq_comm

omit [AnalyticFiltered] in
private lemma trans_ofBijective_apply {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A ≃+ B) (g : B →+ C) (hg : Bijective g) (x : A) :
    (f.trans (AddEquiv.ofBijective g hg)) x = g (f x) := rfl

private lemma e_apply (x : X.HB (Sp.pt s) ℂ n) :
    e s X n x = (X.cohNat (fullUnit (weightSections s))).H n (cast x) :=
  (trans_ofBijective_apply (ZigComparison.zigs X (Sp.pt s) ℂ n).equiv
    ((X.cohNat (fullUnit (weightSections s))).H n)
    (X.qiso_cohNat (fun _ => betti_weight s _) n) x).trans
    (congrArg ((X.cohNat (fullUnit (weightSections s))).H n)
      ((ZigComparison.zigs X (Sp.pt s) ℂ n).equiv_apply x))

omit [AnalyticFiltered] in
private lemma weight_test_eq_extended (R : Type) [AddCommGroup R] :
    weightTest s R =
      FilTest.extended (P := ((anSites s).constants R).Rsections) (basisWeight s R) :=
  rfl

omit [AnalyticFiltered] in
private def WTest (R : Type) [AddCommGroup R] (w : ℤ) (x : X.HB (Sp.pt s) R n) : Prop :=
  ExtendedMember X n (P := ((anSites s).constants R).Rsections) (basisWeight s R) w
    (X.betSh (SFT.anFunctor (Sp.pt s)) R n x)

omit [AnalyticFiltered] in
private lemma W_mem_extended {R : Type} [Ring R] (w : ℤ) (x : X.HB (Sp.pt s) R n) :
    x ∈ X.W s R n w ↔ WTest s X n R w x := by
  unfold WTest ExtendedMember
  rw [X.mem_W_iff s R n w x, weight_test_eq_extended]

omit [AnalyticFiltered] in
private lemma WTest_as_extended (R : Type) [AddCommGroup R] (w : ℤ)
    (x : X.HB (Sp.pt s) R n) :
    WTest s X n R w x =
      ExtendedMember X n (P := ((anSites s).constants R).Rsections) (basisWeight s R) w
        (X.betSh (SFT.anFunctor (Sp.pt s)) R n x) :=
  rfl

/- Use the same named cohomology diagrams in the two filtration readouts
   and in the opposedness proof. -/
omit [AnalyticFiltered] in
def WeightCoordinates {J : Type*} [Category* J] (A : Integrator J)
    {B : J ⥤ Cx} (n : ℤ) (T : FilTest B) (w : ℤ) (e₀ : A.H n B) : Prop :=
  ∃ y, A.hmap (T.inc w) n y = A.hmap T.via n e₀

omit [AnalyticFiltered] in
private def WeightReadout {J : Type*} [Category* J] (A : Integrator J)
    {B : J ⥤ Cx} (T : FilTest B) {V : Type} [AddCommGroup V] [Module ℂ V]
    (n : ℤ) (e₀ : V ≃+ A.H n B) (W : ℤ → Submodule ℂ V) : Prop :=
  ∀ w x, x ∈ W w ↔ WeightCoordinates A n T w (e₀ x)

omit [AnalyticFiltered] in
private lemma mem_extended_iff_with_apply {P : (SchFT K)ᵒᵖ ⥤ Cx.{0}}
    (T : FilTest (restrictBasis P)) (w : ℤ) (z : (X.coh P).H n)
    (e₀ : (I X).H n (restrictBasis P))
    (h : (X.cohNat (fullUnit P)).H n z = e₀) :
    ExtendedMember X n T w z ↔ WeightCoordinates (I X) n T w e₀ := by
  unfold WeightCoordinates
  refine (mem_extended_iff X n T w z).trans ?_
  have h' := congrArg ((I X).hmap T.via n) h
  exact exists_congr fun _ => ⟨fun g => g.trans h', fun g => g.trans h'.symm⟩

private lemma W_e_coordinates (x : X.HB (Sp.pt s) ℂ n) :
    (X.cohNat (fullUnit (weightSections s))).H n (cast x) = e s X n x :=
  (e_apply s X n x).symm

private lemma W_test_coordinates (w : ℤ) (x : X.HB (Sp.pt s) ℂ n) :
    WTest s X n ℂ w x ↔
      WeightCoordinates (I X) n (B := restrictBasis (weightSections s)) (basisWeight s ℂ) w (e s X n x) :=
  (Iff.of_eq (WTest_as_extended s X n ℂ w x)).trans
    (mem_extended_iff_with_apply X n (P := weightSections s) (basisWeight s ℂ)
      w (cast x) (e s X n x) (W_e_coordinates s X n x))

lemma W (w x) :
    x ∈ X.W s ℂ n w ↔
      WeightCoordinates (I X) n (B := restrictBasis (weightSections s)) (basisWeight s ℂ) w (e s X n x) :=
  (W_mem_extended s X n w x).trans (W_test_coordinates s X n w x)

private lemma W_readout :
    WeightReadout (I X) (B := restrictBasis (weightSections s)) (basisWeight s ℂ)
      n (e s X n) (X.W s ℂ n) :=
  W s X n

/-- The holomorphic comparison in the presentation used to define the weight filtration. -/
def weightToHol : Cx.NatX (weightSections s) (Hol s) :=
  _root_.cast (congrArg (fun A => Cx.NatX A (Hol s)) (weightSections_eq_anGod s).symm) (toHol s)

omit [AnalyticFiltered] in
private lemma weightToHol_heq : HEq (weightToHol s) (toHol s) :=
  cast_heq _ _

omit [AnalyticFiltered] in
private lemma weightToHol_eq : weightToHol s = toHol s :=
  eq_of_heq (weightToHol_heq s)

omit [AnalyticFiltered] in
private lemma restrictMap_heq {P Q H : (SchFT K)ᵒᵖ ⥤ Cx}
    (h : P = Q) {a : Cx.NatX P H} {b : Cx.NatX Q H} (e : HEq a b) :
    HEq (restrictMap a) (restrictMap b) := by
  subst Q
  cases e
  rfl

omit [AnalyticFiltered] in
private lemma hmap_fullUnit_naturality {P Q : (SchFT K)ᵒᵖ ⥤ Cx}
    (f : Cx.NatX P Q) (x : (X.coh P).H n) :
    (I X).hmap (restrictMap f) n ((X.cohNat (fullUnit P)).H n x) =
      (X.cohNat ((fullUnit Q).comp f)).H n x := by
  rw [← fullUnit_naturality, Cell.cohNat_comp, Cx.Hom.comp_H]
  rfl

private lemma holBet_weight (x : X.HB (Sp.pt s) ℂ n) :
    (X.cohNat ((fullUnit (Hol s)).comp (weightToHol s))).H n (cast x) = X.holBet s n x := by
  rw [weightToHol_eq, ← holUnit, ← holVia]
  exact (X.holBet_eq s n ((ZigComparison.zigs X (Sp.pt s) ℂ n).zig_betSh x)).symm

lemma hol (x) :
    (I X).hmap (restrictMap (weightToHol s)) n (e s X n x) = X.holBet s n x :=
  (congrArg ((I X).hmap (restrictMap (weightToHol s)) n) (e_apply s X n x)).trans
    ((hmap_fullUnit_naturality X n (weightToHol s) (cast x)).trans (holBet_weight s X n x))

omit [AnalyticFiltered] in
private lemma extended_hmap {P Q : (SNC K)ᵒᵖ ⥤ Cx} (f : Cx.NatX P Q) :
    (I X).hmap f n = (X.cohNat (extendMap f)).H n :=
  rfl

omit [AnalyticFiltered] in
private lemma holFilInc_eq (p : ℤ) :
    holFilInc s p = extendMap ((LogHolOpen s).comp (LogHolinc s p)) :=
  rfl

omit [AnalyticFiltered] in
private lemma F_filter_map (p : ℤ) :
    (X.cohNat (holFilInc s p)).H n =
      (I X).hmap ((LogHolOpen s).comp (LogHolinc s p)) n :=
  (congrArg (fun m => (X.cohNat m).H n) (holFilInc_eq s p)).trans
    (extended_hmap X n ((LogHolOpen s).comp (LogHolinc s p))).symm

omit [AnalyticFiltered] in
private lemma composed_hmap_image_iff {J : Type*} [Category* J] (B : Integrator J)
    {P Q R : J ⥤ Cx} (f : Cx.NatX P Q) (g : Cx.NatX Q R) (i : ℤ)
    (hi : Injective (B.hmap g i)) (z : B.H i Q) :
    (∃ y, B.hmap (g.comp f) i y = B.hmap g i z) ↔ ∃ y, B.hmap f i y = z := by
  rw [B.hmap_comp]
  exact exists_congr fun y => hi.eq_iff

omit [AnalyticFiltered] in
private lemma incHol_apply_hmap (p : ℤ) (y : (X.coh (holFil s p)).H n) :
    X.incHol s n p y = (I X).hmap ((LogHolOpen s).comp (LogHolinc s p)) n y :=
  (show X.incHol s n p y = (X.cohNat (holFilInc s p)).H n y from rfl).trans
    (DFunLike.congr_fun (F_filter_map s X n p) y)

lemma hodge_incHol_injective [LogPurity] (p : ℤ) : Injective (X.incHol s n p) := by
  intro a b hab
  exact inj s (I X) p n ((incHol_apply_hmap s X n p a).symm.trans
    (hab.trans (incHol_apply_hmap s X n p b)))

omit [AnalyticFiltered] in
private lemma restrict_unit_qiso {P : (SchFT K)ᵒᵖ ⥤ Cx}
    (h : ∀ Y : SNC K, ((fullUnit P).app (op Y.U)).Qiso) :
    (unit (restrictBasis P)).Qiso := by
  rw [← restrict_fullUnit]
  exact fun Y => h Y.unop

lemma hodge_unitF [LogPurity] (p : ℤ) : (holFilUnit s p).Qiso := by
  change (unit (LogHolF s p)).Qiso
  exact descent_of_strict ((LogHolOpen s).comp (LogHolinc s p))
    (fun Y i => inj s (Integrator.error Y) p i)
    (restrict_unit_qiso (P := Hol s) (fun Y => qiso_holUnit s Y.U))

attribute [local semireducible] MixedLog.conjugate

lemma conj (x) :
    (I X).hmap (restrictMap (MixedLog.conjugate s)) n (e s X n x) = e s X n (X.barB s n x) := by
  have h := ZigComparison.zigs X (Sp.pt s) ℂ n
  refine (X.cohNat_H_square (fullUnit_naturality (MixedLog.conjugate s)) n (cast x)).trans ?_
  refine congrArg _ ((h.betSh_eq _ _).mpr ?_).symm
  rw [MixedLog.conjugate, ← Coeffs.Hom.rg_arrow]
  exact (h.zig_betSh x).post (starRingEnd ℂ).toAddMonoidHom

private lemma outcome_weight [LogPurity] :
    MixedLog.Outcome (I X) (H := restrictBasis (Hol s))
      (LogHolOpen s) (LogHolinc s) (restrictMap (weightToHol s))
      (restrictMap (MixedLog.conjugate s)) (basisWeight s ℂ) := by
  have eB := congrArg (fun A : (SchFT K)ᵒᵖ ⥤ Cx => restrictBasis A)
    (weightSections_eq_anGod s).symm
  refine MixedLog.Outcome.transport rfl rfl eB rfl ?_ ?_ ?_ ?_ ?_
    (MixedLog.outcome s (I X))
  · exact HEq.rfl
  · intro p
    exact HEq.rfl
  · exact restrictMap_heq (weightSections_eq_anGod s).symm (weightToHol_heq s).symm
  · exact HEq.rfl
  · exact HEq.rfl

omit [AnalyticFiltered] in
def FilterReadout {J : Type*} [Category* J] (A : Integrator J)
    {L H B : J ⥤ Cx} {G : ℤ → J ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (G p) L) (co : Cx.NatX B H)
    {V : Type} [AddCommGroup V] [Module ℂ V] (i : ℤ)
    (e₀ : V ≃+ A.H i B) (P : ℤ → Submodule ℂ V) : Prop :=
  ∀ p x z, A.hmap log i z = A.hmap co i (e₀ x) →
    (x ∈ P p ↔ ∃ y, A.hmap (inc p) i y = z)

omit [AnalyticFiltered] in
private lemma identify_with_readout {J : Type*} [Category* J] {A : Integrator J}
    {L H B : J ⥤ Cx} {G : ℤ → J ⥤ Cx}
    {log : Cx.NatX L H} {inc : ∀ p, Cx.NatX (G p) L}
    {co : Cx.NatX B H} {c : Cx.NatX B B} {T : FilTest B}
    (o : MixedLog.Outcome A log inc co c T) {V : Type} [AddCommGroup V] [Module ℂ V]
    {i : ℤ} (e₀ : V ≃+ A.H i B) (κ : V → V) {W P Q : ℤ → Submodule ℂ V}
    (hw : WeightReadout A T i e₀ W)
    (hp : FilterReadout A log inc co i e₀ P)
    (hk : ∀ x, A.hmap c i (e₀ x) = e₀ (κ x))
    (hq : ∀ p x, x ∈ Q p ↔ κ x ∈ P p) :
    Groups.IsOpposed W P Q :=
  o.identify e₀ κ hw hp hk hq

omit [AnalyticFiltered] in
private def CompositeReadout {J : Type*} [Category* J] (A : Integrator J)
    {L H B : J ⥤ Cx} {G : ℤ → J ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (G p) L) (co : Cx.NatX B H)
    {V : Type} [AddCommGroup V] [Module ℂ V] (i : ℤ)
    (e₀ : V ≃+ A.H i B) (P : ℤ → Submodule ℂ V) : Prop :=
  ∀ p x, x ∈ P p ↔ ∃ y, A.hmap (log.comp (inc p)) i y = A.hmap co i (e₀ x)

omit [AnalyticFiltered] in
private lemma filterReadout_of_composite {J : Type*} [Category* J] (A : Integrator J)
    {L H B : J ⥤ Cx} {G : ℤ → J ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (G p) L) (co : Cx.NatX B H)
    {V : Type} [AddCommGroup V] [Module ℂ V] (i : ℤ)
    (e₀ : V ≃+ A.H i B) (P : ℤ → Submodule ℂ V)
    (hP : CompositeReadout A log inc co i e₀ P) (hi : Injective (A.hmap log i)) :
    FilterReadout A log inc co i e₀ P := by
  intro p x z hz
  have h := hP p x
  rw [← hz] at h
  exact h.trans (composed_hmap_image_iff A (inc p) log i hi z)

omit [AnalyticFiltered] in
private def CellReadout {V : Type} [AddCommGroup V] [Module ℂ V]
    {T : ℤ → (SchFT K)ᵒᵖ ⥤ Cx} {U : (SchFT K)ᵒᵖ ⥤ Cx}
    (f : ∀ p, Cx.NatX (T p) U) (b : V → (X.coh U).H n)
    (P : ℤ → Submodule ℂ V) : Prop :=
  ∀ p x, x ∈ P p ↔ ∃ y, (X.cohNat (f p)).H n y = b x

omit [AnalyticFiltered] in
private lemma cellReadout_to_composite
    {L H B : (SNC K)ᵒᵖ ⥤ Cx} {G : ℤ → (SNC K)ᵒᵖ ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (G p) L) (co : Cx.NatX B H)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (e₀ : V ≃+ (I X).H n B) (P : ℤ → Submodule ℂ V)
    {T : ℤ → (SchFT K)ᵒᵖ ⥤ Cx} {U : (SchFT K)ᵒᵖ ⥤ Cx}
    (f : ∀ p, Cx.NatX (T p) U) (b : V → (X.coh U).H n)
    (hm : CellReadout X n f b P)
    (hT : T = fun p => extend (G p)) (hU : U = extend H)
    (hf : ∀ p, HEq (f p) (extendMap (log.comp (inc p))))
    (hb : ∀ x, HEq (b x) ((I X).hmap co n (e₀ x))) :
    CompositeReadout (I X) log inc co n e₀ P := by
  subst T U
  intro p x
  have h := hm p x
  rw [eq_of_heq (hf p), eq_of_heq (hb x)] at h
  exact h

private lemma F_member : CellReadout X n (holFilInc s) (X.holBet s n) (X.F s n) :=
  fun p x => X.mem_F_holBet s n p x

omit [AnalyticFiltered] in
private lemma holFil_eq_extend : holFil s = fun p => extend (LogHolF s p) := rfl

omit [AnalyticFiltered] in
private lemma holExt_eq_extend : holExt s = extend (restrictBasis (Hol s)) := rfl

omit [AnalyticFiltered] in
private lemma holFilInc_heq_extend (p : ℤ) :
    HEq (holFilInc s p) (extendMap ((LogHolOpen s).comp (LogHolinc s p))) :=
  heq_of_eq (holFilInc_eq s p)

private lemma holBet_heq (x : X.HB (Sp.pt s) ℂ n) :
    HEq (X.holBet s n x) ((I X).hmap (restrictMap (weightToHol s)) n (e s X n x)) :=
  heq_of_eq (hol s X n x).symm

private lemma F_composite :
    CompositeReadout (I X) (H := restrictBasis (Hol s)) (LogHolOpen s) (LogHolinc s) (restrictMap (weightToHol s))
      n (e s X n) (X.F s n) :=
  cellReadout_to_composite X n (H := restrictBasis (Hol s)) (LogHolOpen s) (LogHolinc s) (restrictMap (weightToHol s))
    (e s X n) (X.F s n) (holFilInc s) (X.holBet s n) (F_member s X n)
    (holFil_eq_extend s) (holExt_eq_extend s) (holFilInc_heq_extend s) (holBet_heq s X n)

lemma F :
    FilterReadout (I X) (H := restrictBasis (Hol s)) (LogHolOpen s) (LogHolinc s) (restrictMap (weightToHol s))
      n (e s X n) (X.F s n) :=
  filterReadout_of_composite (I X) (H := restrictBasis (Hol s)) (LogHolOpen s) (LogHolinc s)
    (restrictMap (weightToHol s)) n (e s X n) (X.F s n)
    (F_composite s X n) ((I X).qiso (qiso_LogHolOpen s) n).1

lemma opposed [LogPurity] : Groups.IsOpposed (X.W s ℂ n) (X.F s n) (X.barF s n) :=
  identify_with_readout (H := restrictBasis (Hol s)) (B := restrictBasis (weightSections s))
    (outcome_weight s X) (i := n) (W := X.W s ℂ n)
    (P := X.F s n) (Q := X.barF s n) (e s X n) (X.barB s n)
    (W_readout s X n)
    (F s X n) (fun x => conj s X n x) (fun p x => X.mem_barF s n p x)

end MixedAssembly

theorem HodgeComparison.assemblyStep [AnalyticFiltered] [LogPurity] :
    HodgeComparison where
  inj X s n p := MixedAssembly.hodge_incHol_injective s X n p
  unitF s p := MixedAssembly.hodge_unitF s p

theorem Mixed.assemblyStep [HodgeComparison] [LogPurity] : Mixed where
  opposed X s i := MixedAssembly.opposed s X i
  viaW s := MixedAssembly.via s
  unitW s := MixedAssembly.weight s

end Geo
end OAI.NumberTheory.Transcendence
