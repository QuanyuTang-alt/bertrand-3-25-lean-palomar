module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurity
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLeray
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Weight
public import OAI.NumberTheory.Transcendence.Geo.Log.Constants
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# Mixed Hodge theory from logarithmic purity

Set up the comparison to smooth forms for the whole diagram
of good pairs. For any integrator we obtain strictness for F and
weights and a criterion for opposition via the unfiltered comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence

private theorem Cx.NatX.hext {J : Type*} [Category* J]
    {A A' B B' : J ⥤ Cx} {f : Cx.NatX A B} {g : Cx.NatX A' B'}
    (eA : A = A') (eB : B = B') (h : ∀ j, HEq (f.app j) (g.app j)) : HEq f g := by
  cases eA
  cases eB
  exact heq_of_eq (Cx.NatX.ext fun i => eq_of_heq (h i))

open DiffSpace

theorem DiffSpace.SheafTheory.hyper_nat_heq {J : Type*} [Category* J]
    (S : SheafTheory) {X Y : J ⥤ DiffSpace} (η : X ⟶ Y) :
    HEq (S.hyper.nat η) (S.nat η).rg := by
  apply Cx.NatX.hext (S.hyper_eval Y) (S.hyper_eval X)
  intro i
  rw [Theory.nat_app, Coeffs.Arrow.rg_app]
  exact HEq.rfl


end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Geo.MixedLog

open Analytic Deligne DiffSpace SnPair

attribute [local implicit_reducible] openF barF

variable {K : Type} [Field K] (s : K →+* ℂ)

abbrev T := (anSites s).pre (barF _)
abbrev S := (anSites s).pre (openF _)
abbrev B : Coeffs (S s) := (S s).constants ℂ
abbrev j : (S s).Map (T s) := (anSites s).preMap (snOpen _)

@[implicit_reducible] def L : Coeffs (T s) :=
  deRham.coeffs (logHolSpaces s)

def w : (L s).WFil := weightCoeffs _

open AlgebraicGeometry
abbrev onOpen := openF _ ⋙ SFT.anPlotFunctor (Sp.pt s)

@[implicit_reducible] def H : Coeffs (S s) :=
  deRham.coeffs (SnPair.openF _ ⋙ holSpaces s)

@[implicit_reducible] def R : Coeffs (S s) :=
  (PlotCat.smoothCoeffs .hol).pre (onOpen s)

def log : (L s).Arrow (H s) :=
  deRham.nat (spacesOpenHol s)

def u : (H s).Hom (R s) :=
  PlotCat.holToSmooth.cxHom.pre (onOpen s)

def a : (L s).Arrow (R s) :=
  (u s).arrow.comp (log s)

def co : (B s).Hom (H s) :=
  PlotCat.holConst.single.pre (onOpen s)

def b : (B s).Hom (R s) :=
  (PlotCat.smoothConst _).single.pre (onOpen s)

def σ : (R s).Hom (R s) :=
  (PlotCat.smoothBar _).cxHom.pre (onOpen s)

def c : (B s).Hom (B s) :=
  Coeffs.Hom.const _ (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)

lemma log_base : (log s).base = j s := rfl

lemma a_base : (a s).base = j s :=
  (Sites.Map.comp_id (log s).base).trans (log_base s)

lemma invol : (σ s).comp (σ s) = Coeffs.Hom.id _ :=
  congrArg (fun t => (CDGACoeffs.Map.cxHom t).pre (onOpen s)) (PlotCat.smoothBar_twice _)

lemma comm : (σ s).comp (b s) = (b s).comp (c s) := by
  apply Coeffs.Hom.arrow_injective
  rw [Coeffs.Hom.comp_arrow,Coeffs.Hom.comp_arrow]
  exact congrArg (fun t => Coeffs.Arrow.pre t (onOpen s)) (PlotCat.smoothBar_const _).single

lemma u_co : (u s).comp (co s) = b s := by
  have e : PlotCat.holToSmooth.cxHom.comp PlotCat.holConst.single =
      (PlotCat.smoothConst _).single := by
    apply Coeffs.Hom.arrow_injective
    rw [Coeffs.Hom.comp_arrow]
    refine PlotCat.holToSmooth_const.single.trans ?_
    change Coeffs.Arrow.comp _ (Coeffs.Arrow.const (Sites.Map.id _)
      (Cx.single.map 0 (AddMonoidHom.id ℂ))) = _
    rw [Cx.single.map_id, Coeffs.Arrow.const_id, Coeffs.Arrow.comp_id]
  exact congrArg (fun t => Coeffs.Hom.pre t (onOpen s)) e

attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg Geom.pushCx

lemma u_qiso : (u s).rg.Qiso :=
  fun Y => (Form.shOfHol_qiso (Y.unop.U.pt (Sp.pt s))).rg

lemma pure [LogPurity] : Coeffs.Log.PureOpen (w s) (j s) (a s) (σ s) (b s) (c s) where
  nonneg Y := Form.sh_isGE (Y.U.pt (Sp.pt s))
  nonnegB _ _ := Cx.single.isGE
  invol := invol s
  base := a_base s
  comm := comm s
  qiso Y := Form.shConst_qiso (Y.U.pt (Sp.pt s))
  opposed Y := LogPurity.opposed Y (Sp.pt s)

/-- Package the consequences. -/
structure Outcome {J : Type*} [Category* J] (I : Integrator J)
    {L H B : J ⥤ Cx} {F : ℤ → J ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (F p) L)
    (co : Cx.NatX B H) (c : Cx.NatX B B) (t : FilTest B) : Prop where
  inj_F (p n) : Injective (I.hmap (inc p) n)
  inj_W (w n) : Injective (I.hmap (t.inc w) n)
  identify {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℤ}
    (e : V ≃+ I.H n B) (κ : V → V)
    {W P Q : ℤ → Submodule ℂ V}
    (hw : ∀ w x, x ∈ W w ↔ ∃ y, I.hmap (t.inc w) n y = I.hmap t.via n (e x))
    (hp : ∀ p x z, I.hmap log n z = I.hmap co n (e x) →
      (x ∈ P p ↔ ∃ y, I.hmap (inc p) n y = z))
    (hk : ∀ x, I.hmap c n (e x) = e (κ x))
    (hq : ∀ p x, x ∈ Q p ↔ κ x ∈ P p) :
    Groups.IsOpposed W P Q


theorem Outcome.transport {J : Type*} [Category* J] {I : Integrator J}
    {L L' H H' B B' : J ⥤ Cx} {F F' : ℤ → J ⥤ Cx}
    {l : Cx.NatX L H} {l' : Cx.NatX L' H'}
    {f : ∀ p, Cx.NatX (F p) L} {f' : ∀ p, Cx.NatX (F' p) L'}
    {c : Cx.NatX B H} {c' : Cx.NatX B' H'} {k : Cx.NatX B B} {k' : Cx.NatX B' B'}
    {t : FilTest B} {t' : FilTest B'}
    (eL : L = L') (eH : H = H') (eB : B = B') (eF : F = F')
    (el : HEq l l') (ef : ∀ p, HEq (f p) (f' p))
    (ec : HEq c c') (ek : HEq k k') (et : HEq t t')
    (ho : Outcome I l f c k t) : Outcome I l' f' c' k' t' := by
  cases eL
  cases eH
  cases eB
  cases eF
  have eqf : f = f' := funext fun p => eq_of_heq (ef p)
  rw [← eq_of_heq el, ← eqf, ← eq_of_heq ec, ← eq_of_heq ek, ← eq_of_heq et]
  exact ho


private theorem hyper_nat_reindex {A J : Type*} [Category* A] [Category* J]
    (S : SheafTheory) {G : J ⥤ A} {X : A ⥤ DiffSpace} {Y : J ⥤ DiffSpace}
    (η : G ⋙ X ⟶ Y) :
    HEq (show Cx.NatX (S.hyper.eval Y) (G.op ⋙ S.hyper.eval X) from S.hyper.nat η)
      (S.nat η).rg :=
  S.hyper_nat_heq η

private theorem hyper_cut_heq {J : Type*} [Category* J] (S : SheafTheory)
    (Y : J ⥤ DiffSpace) (p : ℤ) :
    HEq ((S.cut p).ι.hyper.eval Y) (((S.coeffs Y).cut p).ι.rg) := by
  with_unfolding_all rfl


set_option maxHeartbeats 220000 in
private theorem log_public : HEq (LogHolOpen s) (log s).rg :=
  hyper_nat_reindex deRham (G := openF _) (X := holSpaces s) (spacesOpenHol s)

set_option maxHeartbeats 220000 in
private theorem cut_public (p : ℤ) : HEq (LogHolinc s p) (((L s).cut p).ι.rg) :=
  hyper_cut_heq deRham (logHolSpaces s) p

private theorem cut_base_diagram {J : Type*} [Category* J] (S : SheafTheory)
    (Y : J ⥤ DiffSpace) (p : ℤ) :
    (S.cut p).sh.hyper.eval Y = ((S.coeffs Y).cut p).cx.Rsections := by
  with_unfolding_all rfl

private theorem cut_public_diagram (p : ℤ) : LogHolF s p = ((L s).cut p).cx.Rsections :=
  cut_base_diagram deRham (logHolSpaces s) p

private theorem log_source_diagram : LogHol s = (L s).Rsections :=
  deRham.hyper_eval (logHolSpaces s)

private theorem log_head_diagram {A J : Type*} [Category* A] [Category* J]
    (S : SheafTheory) (G : J ⥤ A) (X : A ⥤ DiffSpace) :
    G.op ⋙ S.hyper.eval X = (S.coeffs (G ⋙ X)).Rsections :=
  ((S.hyper.eval_reindex X G).symm).trans (S.hyper_eval (G ⋙ X))

private theorem log_public_diagram : (openF (Sp K)).op ⋙ Hol s = (H s).Rsections :=
  log_head_diagram deRham (openF _) (holSpaces s)



variable [LogPurity] (I : Integrator (SNC K)ᵒᵖ)

section

attribute [local irreducible] L H R log u b co σ c

private theorem raw :
    Outcome I (log s).rg (fun p => ((L s).cut p).ι.rg)
      (co s).rg (c s).rg ((j s).weightTest (B s)) where
  inj_F := (pure s).injective_cut I
  inj_W := (pure s).injective_weight I
  identify {_} _ _ {n} e κ {_ _ _} hw hp hk hq := by
    refine (pure s).identify I e κ hw ?_ hk hq
    intro p x z g
    refine hp p x z ?_
    have hi : Injective (I.hmap (u s).rg n) := (I.qiso (u_qiso s) n).1
    rw [a, Coeffs.Arrow.rg_comp, Coeffs.Hom.rg_arrow, ← u_co,
      Coeffs.Hom.rg_comp, I.hmap_comp, I.hmap_comp] at g
    exact hi g

end

def conjugate : Cx.NatX ((anSites s).constants ℂ).Rsections
    ((anSites s).constants ℂ).Rsections :=
  (Coeffs.Hom.const (anSites s) (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).rg

omit [LogPurity] in
private lemma co_rg : (co s).rg = restrictMap (toHol s) := rfl

omit [LogPurity] in
private lemma c_rg : (c s).rg = restrictMap (conjugate s) := rfl

omit [LogPurity] in
private lemma weight_test :
    (j s).weightTest (B s) = snTest ((anSites s).constants ℂ) := rfl

private theorem constant_public_diagram :
    restrictBasis ((anSites s).constants ℂ).Rsections = (B s).Rsections :=
  (Coeffs.Rsections_pre ((anSites s).constants ℂ) (openF _)).symm

set_option maxHeartbeats 500000 in
theorem outcome :
    Outcome I (LogHolOpen s) (LogHolinc s)
      (restrictMap (toHol s)) (restrictMap (conjugate s)) (snTest ((anSites s).constants ℂ)) :=
  Outcome.transport (log_source_diagram s).symm (log_public_diagram s).symm
    (constant_public_diagram s).symm (funext fun p => (cut_public_diagram s p).symm)
    (log_public s).symm (fun p => (cut_public s p).symm)
    (heq_of_eq (co_rg s)) (heq_of_eq (c_rg s)) (heq_of_eq (weight_test s)) (raw s I)

end OAI.NumberTheory.Transcendence.Geo.MixedLog
