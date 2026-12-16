module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers
public import OAI.NumberTheory.Transcendence.Geo.Along.Cross
public import OAI.NumberTheory.Transcendence.Deep.Et.Cup
import OAI.NumberTheory.Transcendence.Deep.Artin.Cross

/-! # Étale transport and products -/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix CategoryTheory MonoidalCategory Module
open scoped Kronecker

namespace OAI.NumberTheory.Transcendence.Cell
open MumfordTate

variable [ArtinKit] (p : ℕ) [Fact p.Prime] {i j d : ℤ} (h : i+j=d)

section AlongCross

variable {S : Scheme.{0}} {s : S.pt ℂ}
    {X Y : Cell (SFT S)} {L : Type} [Field L] [IsAlgClosed L]
    {X' Y' : Cell (SchFT L)} {t : (Sp L).pt ℂ} {u : Sp L ⟶ S}
    (f : Along X' X u) (g : Along Y' Y u) (e : u.pt t = s)
    (x : X.HB s ℚ i) (y : Y.HB s ℚ j)

-- Name the three values in the same étale cohomology group before composing.
private abbrev etLiftOfCross : (X' ⊗ Y').ET p d :=
  (f.prod g).etLift p d e (crossB s ℚ h x y)

private abbrev betOfPulledCross : (X' ⊗ Y').ET p d :=
  (X' ⊗ Y').BET t p d (crossB t ℚ h (f.pullB ℚ i e x) (g.pullB ℚ j e y))

private abbrev crossOfEtLift : (X' ⊗ Y').ET p d :=
  crossET p h (f.etLift p i e x) (g.etLift p j e y)

private lemma etLiftOfCross_eq :
    etLiftOfCross p h f g e x y = betOfPulledCross p h f g e x y :=
  congrArg (fun z : (X' ⊗ Y').HB t ℚ d => (X' ⊗ Y').BET t p d z)
    (Along.pullB_crossB ℚ h e f g x y)

private lemma betOfPulledCross_eq :
    betOfPulledCross p h f g e x y = crossOfEtLift p h f g e x y :=
  BET_crossB t p h (f.pullB ℚ i e x) (g.pullB ℚ j e y)

private lemma etLift_cross_eq : etLiftOfCross p h f g e x y = crossOfEtLift p h f g e x y :=
  (etLiftOfCross_eq p h f g e x y).trans (betOfPulledCross_eq p h f g e x y)

lemma Along.etLift_crossB :
    (f.prod g).etLift p d e (crossB s ℚ h x y) =
      crossET p h (f.etLift p i e x) (g.etLift p j e y) :=
  etLift_cross_eq p h f g e x y

end AlongCross

variable {k : Type} [Field k] {s t : k →+* ℂ} {X Y : Cell (SchFT k)}
  {l m n : Type} [DecidableEq l] [Fintype l] [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

lemma etTrans_cross (hs : LandsIn s qbar) (ht : LandsIn t qbar)
    {σ : GQ} (e : ∀ a, σ (hs.lift a) = ht.lift a)
    (a : Basis l ℚ (X.HB (Sp.pt s) ℚ i))
    (b : Basis m ℚ (Y.HB (Sp.pt s) ℚ j))
    (c : Basis n ℚ ((X ⊗ Y).HB (Sp.pt s) ℚ d))
    (a' : Basis l ℚ (X.HB (Sp.pt t) ℚ i))
    (b' : Basis m ℚ (Y.HB (Sp.pt t) ℚ j))
    (c' : Basis n ℚ ((X ⊗ Y).HB (Sp.pt t) ℚ d)) :
    (LinearMap.toMatrix (a'.tensorProduct b') c' (TensorProduct.lift (crossB _ ℚ h))).map
        (algebraMap ℚ ℚ_[p]) *
      ((X.etTrans p σ a a').val ⊗ₖ (Y.etTrans p σ b b').val) =
    ((X ⊗ Y).etTrans p σ c c').val *
      (LinearMap.toMatrix (a.tensorProduct b) c (TensorProduct.lift (crossB _ ℚ h))).map
        (algebraMap ℚ ℚ_[p]) := by
  let f := X.bc (Sp.map ht.lift)
  let g := Y.bc (Sp.map ht.lift)
  have he := qbarPtAt_lift hs ht e
  have w := (f.expresses_etTrans p he ht.pt_lift a a').pair
    (g.expresses_etTrans p he ht.pt_lift b b') (crossET p h)
  simp only [← Along.etLift_crossB] at w
  symm
  exact w.square ((f.prod g).expresses_etTrans p he ht.pt_lift c c')
    ((Expresses.toMatrix_lift a b c _).mapₛₗ _)
    ((Expresses.toMatrix_lift a' b' c' _).mapₛₗ _)
    (c'.formsBasis.map_bc
      (((X.isCart_bc _).prod (Y.isCart_bc _)).isBC_etLift ..)).linearIndependent

end OAI.NumberTheory.Transcendence.Cell
