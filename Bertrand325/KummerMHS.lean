module
public import Bertrand325.KummerOpposition
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
public import OAI.NumberTheory.Transcendence.Groups.Hodge.MTTannaka
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : ι → ℂ)

/-- The actual computed weight filtration is defined over ℚ in the full
upstream automorphism-invariance sense, not merely conjugation-invariant. -/
theorem kummerWeightFiltration_definedOver (w : ℤ) :
    DefinedOver ℚ (SetLike.coe (kummerWeightFiltration (ι:=ι) w)) := by
  intro σ hσ v hv
  unfold kummerWeightFiltration at hv ⊢
  split_ifs at hv ⊢
  · change v ∈ (⊥ : Submodule ℂ (Option ι → ℂ)) at hv
    have hz : v=0 := (Submodule.mem_bot ℂ).mp hv
    subst v
    change (fun i : Option ι ↦ σ 0) ∈ (⊥ : Submodule ℂ (Option ι → ℂ))
    simp only [map_zero]
    exact rfl
  · change v ∈ kummerTateLine (ι:=ι) at hv
    change (fun i ↦ σ (v i)) ∈ kummerTateLine (ι:=ι)
    rw [mem_kummerTateLine] at hv ⊢
    intro i
    change σ (v (some i))=0
    rw [hv i,map_zero]
  · trivial

/-- The conjugate row is literally upstream complex-conjugate filtration. -/
theorem kummerConjugateFiltration_eq_conjSub :
    kummerConjugateFiltration L = fun p ↦ conjSub (kummerHodgeFiltration L p) := by
  funext p
  apply Submodule.ext
  intro v
  exact kummerConjugateFiltration_mem L p v

/-- A real rational mixed Hodge structure in the upstream library, assembled
from the actual Kummer integral first row and rational Tate weight line.
Identification with the suspension's three realizations remains separate. -/
def kummerComputedMHS : MHS (Option ι) where
  W := kummerWeightFiltration
  F := kummerHodgeFiltration L
  defined_W := kummerWeightFiltration_definedOver
  opposed := by
    have h := kummer_actual_filtrations_opposed L
    rw [kummerConjugateFiltration_eq_conjSub] at h
    exact {
      monoW := h.monoW
      antiF := h.antiF
      antiG := h.antiG
      botW := h.botW
      topW := h.topW
      botF := h.botF
      topF := h.topF
      botG := h.botG
      topG := h.topG
      disjoint := h.disjoint
      spanning := h.spanning }

/-- Exact Hodge hyperplane characterization of the constructed true MHS. -/
theorem kummerComputedMHS_F_zero (v : Option ι → ℂ) :
    v ∈ (kummerComputedMHS L).F 0 ↔ theta*v none+∑ i, L i*v (some i)=0 := by
  change v ∈ kummerHodgeFiltration L 0 ↔ _
  simp only [kummerHodgeFiltration,lt_irrefl,ite_false,ite_true,
    kummerMergedFirstRowKernel,LinearMap.mem_ker,kummerMergedIntegralPairing_logClass]

/-- Source rational nonsplitting in the actual constructed MHS, rather than
in an abstract matrix with a postulated filtration. -/
theorem kummerComputedMHS_no_rational_Hodge
    (hL : LinearIndependent ℚ (Option.elim' theta L)) (a : Option ι → ℚ)
    (ha : (fun i ↦ (a i : ℂ)) ∈ (kummerComputedMHS L).F 0) : a=0 := by
  apply kummerMerged_no_rational_firstRow_kernel L hL a
  simpa only [mul_comm] using (kummerComputedMHS_F_zero L _).mp ha

/-- Exact rational weight-zero quotient coordinates of the actual MHS. -/
theorem kummerComputedMHS_weight_minus_two (v : Option ι → ℂ) :
    v ∈ (kummerComputedMHS L).W (-2) ↔ ∀ i, v (some i)=0 := by
  change v ∈ kummerWeightFiltration (ι:=ι) (-2) ↔ _
  simp only [kummerWeightFiltration,lt_irrefl,ite_false,show (-2:ℤ)<0 by omega,ite_true]
  exact mem_kummerTateLine v

/-- The constructed actual MHS has only the Tate and unit weights. -/
theorem kummerComputedMHS_weight_step :
    (kummerComputedMHS L).W (-1) = (kummerComputedMHS L).W (-2) := by
  change kummerWeightFiltration (ι:=ι) (-1)=kummerWeightFiltration (ι:=ι) (-2)
  simp [kummerWeightFiltration]

/-- The source first-row hyperplane has precisely the expected dimension in
this actual mixed Hodge structure. This is not an MT-group dimension claim. -/
theorem kummerComputedMHS_hodge_finrank :
    Module.finrank ℂ ((kummerComputedMHS L).F 0) = Fintype.card ι := by
  change Module.finrank ℂ (kummerHodgeFiltration L 0)=_
  simp only [kummerHodgeFiltration,lt_irrefl,ite_false,ite_true]
  exact kummerMergedFirstRow_finrank L

/-- The actual Deligne bidegree (-1,-1) is exactly the rational Tate loop line. -/
theorem kummerComputedMHS_piece_tate :
    (kummerComputedMHS L).piece (-1,-1) = kummerTateLine (ι:=ι) := by
  change delignePiece kummerWeightFiltration (kummerHodgeFiltration L)
    (fun q ↦ conjSub (kummerHodgeFiltration L q)) (-1,-1) = _
  rw [← kummerConjugateFiltration_eq_conjSub]
  unfold delignePiece
  simp [kummerWeightFiltration,kummerHodgeFiltration,kummerConjugateFiltration,
    inf_sup_self]

/-- The actual Deligne bidegree (0,0) is exactly the integral first-row kernel. -/
theorem kummerComputedMHS_piece_unit :
    (kummerComputedMHS L).piece (0,0) = kummerMergedFirstRowKernel L := by
  change delignePiece kummerWeightFiltration (kummerHodgeFiltration L)
    (fun q ↦ conjSub (kummerHodgeFiltration L q)) (0,0) = _
  rw [← kummerConjugateFiltration_eq_conjSub]
  unfold delignePiece
  have ht : deligneTail kummerWeightFiltration (kummerConjugateFiltration L) 0 0 =
      kummerTateLine (ι:=ι) := by
    apply le_antisymm
    · apply iSup₂_le
      intro j hj
      simp only [sub_zero]
      by_cases h1 : j < -2
      · simp [kummerWeightFiltration,h1]
      by_cases h2 : j < 0
      · exact inf_le_left.trans (by simp [kummerWeightFiltration,h1,h2])
      have hj0 : j=0 := by omega
      subst j
      simp [kummerConjugateFiltration]
    · exact le_iSup₂_of_le (-2) (by omega) (by simp [kummerWeightFiltration,kummerConjugateFiltration])
  change kummerWeightFiltration (ι:=ι) 0 ⊓ kummerHodgeFiltration L 0 ⊓
    (kummerWeightFiltration (ι:=ι) 0 ⊓ kummerConjugateFiltration L 0 ⊔
      deligneTail kummerWeightFiltration (kummerConjugateFiltration L) 0 0) = _
  rw [ht]
  simp only [kummerWeightFiltration,
    show ¬(0:ℤ)< -2 by omega,show ¬(0:ℤ)<0 by omega,ite_false,
    kummerHodgeFiltration,kummerConjugateFiltration,ite_true,top_inf_eq]
  rw [sup_comm,kummerTate_sup_conjugateRow,inf_top_eq]

/-- The true Hodge torus acts on the actual rational Tate line by the Tate
character, computed using its proved Deligne bidegree. -/
theorem kummerComputedMHS_action_tate (t : HT) (v : Option ι → ℂ)
    (hv : v ∈ kummerTateLine (ι:=ι)) :
    ((kummerComputedMHS L).action t).val *ᵥ v = hodgeChar (-1,-1) t • v := by
  apply MHS.action_mulVec
  rw [kummerComputedMHS_piece_tate]
  exact hv

/-- It acts identically on the actual first-row Hodge complement. -/
theorem kummerComputedMHS_action_kernel (t : HT) (v : Option ι → ℂ)
    (hv : v ∈ kummerMergedFirstRowKernel L) :
    ((kummerComputedMHS L).action t).val *ᵥ v = v := by
  have h := (kummerComputedMHS L).action_mulVec t
    (show v ∈ (kummerComputedMHS L).piece (0,0) from
      (kummerComputedMHS_piece_unit L) ▸ hv)
  simpa [hodgeChar_apply] using h

/-- Complete actual Hodge-action formula on every vector. The first-row
coefficient is taken from the true dlog integral, not an arbitrary parameter. -/
theorem kummerComputedMHS_action_formula (t : HT) (v : Option ι → ℂ) :
    ((kummerComputedMHS L).action t).val *ᵥ v =
      v + ((hodgeChar (-1,-1) t-1)*
        (kummerMergedIntegralPairing L (kummerMergedLogClass L) v/theta)) •
          Pi.single none (1:ℂ) := by
  let c := kummerMergedIntegralPairing L (kummerMergedLogClass L) v/theta
  let e : Option ι → ℂ := Pi.single none 1
  have he : c • e ∈ kummerTateLine (ι:=ι) := Submodule.mem_span_singleton.mpr ⟨c,rfl⟩
  have hk : v-c • e ∈ kummerMergedFirstRowKernel L := by
    change kummerMergedIntegralPairing L (kummerMergedLogClass L) (v-c • e)=0
    rw [map_sub,map_smul,kummerMergedIntegralPairing_logClass]
    have heθ : kummerMergedIntegralPairing L (kummerMergedLogClass L) e=theta := by
      rw [kummerMergedIntegralPairing_logClass]
      simp [e]
    rw [heθ]
    change _-(_/theta)*theta=0
    rw [div_mul_cancel₀ _ theta_ne_zero,kummerMergedIntegralPairing_logClass,sub_self]
  have hs : v = c • e+(v-c • e) := by abel
  conv_lhs => rw [hs]
  rw [Matrix.mulVec_add,kummerComputedMHS_action_tate L t _ he,
    kummerComputedMHS_action_kernel L t _ hk]
  rw [smul_smul]
  change (hodgeChar (-1,-1) t*c) • e+(v-c • e) = v+((hodgeChar (-1,-1) t-1)*c) • e
  module

/-- Every path coordinate is fixed by the actual Hodge torus. -/
theorem kummerComputedMHS_action_path (t : HT) (v : Option ι → ℂ) (i : ι) :
    (((kummerComputedMHS L).action t).val *ᵥ v) (some i) = v (some i) := by
  rw [kummerComputedMHS_action_formula]
  simp

/-- The Tate coordinate of the real Hodge torus action has the actual affine
translation coefficients L/θ. This is not a chosen triangular comparison matrix. -/
theorem kummerComputedMHS_action_tateCoordinate (t : HT) (v : Option ι → ℂ) :
    (((kummerComputedMHS L).action t).val *ᵥ v) none =
      hodgeChar (-1,-1) t*v none+
        (hodgeChar (-1,-1) t-1)*(∑ i, L i*v (some i))/theta := by
  rw [kummerComputedMHS_action_formula]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  rw [kummerMergedIntegralPairing_logClass]
  field_simp [theta_ne_zero]
  ring

/-- A rational lift of a nonzero unit quotient vector cannot be Hodge in the
actual constructed Kummer mixed Hodge structure. -/
theorem kummerComputedMHS_no_rational_lift
    (hL : LinearIndependent ℚ (Option.elim' theta L)) (β : ι → ℚ) (hβ : β≠0) :
    ¬∃ c : ℚ, (fun i ↦ ((Option.elim' c β : Option ι → ℚ) i : ℂ)) ∈ (kummerComputedMHS L).F 0 := by
  rintro ⟨c,hc⟩
  have ha := kummerComputedMHS_no_rational_Hodge L hL (Option.elim' c β) hc
  apply hβ
  funext i
  exact congrFun ha (some i)

/-- The inclusion of the actual rational Tate line and quotient path
coordinates form an exact sequence of rational vector spaces. -/
theorem kummerComputedMHS_rational_exact :
    LinearMap.range (LinearMap.single ℚ (fun _ : Option ι ↦ ℚ) none) =
      LinearMap.ker (LinearMap.pi (fun i : ι ↦ LinearMap.proj (some i))) := by
  apply Submodule.ext
  intro v
  simp only [LinearMap.mem_range,LinearMap.mem_ker]
  constructor
  · rintro ⟨c,rfl⟩
    funext i
    simp
  · intro hv
    refine ⟨v none,?_⟩
    funext j
    cases j with
    | none => simp
    | some i =>
      have hi := congrFun hv i
      simpa using hi.symm

/-- The actual Hodge torus's matrix is computed entrywise from the real
period row. This is a consequence of the constructed MHS, not its definition. -/
theorem kummerComputedMHS_action_matrix (t : HT) :
    ((kummerComputedMHS L).action t).val = fun i j ↦
      match i,j with
      | none,none => hodgeChar (-1,-1) t
      | none,some a => (hodgeChar (-1,-1) t-1)*L a/theta
      | some a,none => 0
      | some a,some b => if a=b then 1 else 0 := by
  apply Matrix.ext
  intro i j
  have hcol : (((kummerComputedMHS L).action t).val *ᵥ Pi.single j 1) i =
      ((kummerComputedMHS L).action t).val i j := by
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [← hcol]
  cases i with
  | none =>
    rw [kummerComputedMHS_action_tateCoordinate]
    cases j with
    | none => simp
    | some a => simp [Pi.single_apply]
  | some a =>
    rw [kummerComputedMHS_action_path]
    cases j with
    | none => simp
    | some b => simp [Pi.single_apply,eq_comm]

/-- The actual calculated Kummer MHS's rational algebraic MT group is its
Tannakian group, consuming the kernel-checked upstream theorem with no new axiom. -/
theorem kummerComputedMHS_mt_tannaka :
    (∀ (R : Type) [CommRing R] [Algebra ℚ R],
      Function.Injective ((kummerComputedMHS L).mtEval R) ∧
      Set.range ((kummerComputedMHS L).mtEval R) = modelPoints ℚ (kummerComputedMHS L).mt R) ∧
      Set.range ((kummerComputedMHS L).mtEval ℂ) = (kummerComputedMHS L).mt :=
  MHS.mtTannaka (kummerComputedMHS L)

/-- A pure unit quotient MHS with the actual path-coordinate index set. -/
def kummerUnitMHS : MHS ι := MHS.step ι 0

/-- The rational quotient matrix remembers the original path coordinates. -/
def kummerPathQuotient : Matrix ι (Option ι) ℚ := fun i j ↦ if j=some i then 1 else 0

theorem kummerPathQuotient_mulVec (v : Option ι → ℂ) :
    (kummerPathQuotient (ι:=ι)).map (algebraMap ℚ ℂ) *ᵥ v = fun i ↦ v (some i) := by
  funext i
  simp [kummerPathQuotient,Matrix.mulVec,dotProduct]

/-- The actual rational quotient is a morphism of real mixed Hodge structures.
It is not merely a map preserving an assigned matrix. -/
theorem kummerPathQuotient_isHom :
    (kummerComputedMHS L).IsHom (kummerUnitMHS (ι:=ι))
      ((kummerPathQuotient (ι:=ι)).map (algebraMap ℚ ℂ)) := by
  apply MHS.isHom_iff.mpr
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩
  · intro t
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,kummerPathQuotient_mulVec,kummerPathQuotient_mulVec]
    change (fun i ↦ (((kummerComputedMHS L).action t).val *ᵥ v) (some i)) =
      ((MHS.step ι 0).action t).val *ᵥ (fun i ↦ v (some i))
    rw [MHS.step_action]
    simp only [hodgeChar_apply,zpow_zero,mul_one,one_smul,Matrix.one_mulVec]
    funext i
    exact kummerComputedMHS_action_path L t v i

/-- The actual MHS quotient is surjective. -/
theorem kummerPathQuotient_surjective :
    Function.Surjective (((kummerPathQuotient (ι:=ι)).map (algebraMap ℚ ℂ)).mulVec) := by
  intro v
  refine ⟨Option.elim' 0 v,?_⟩
  rw [kummerPathQuotient_mulVec]
  rfl

/-- The actual unit quotient belongs to the tensor category generated by
this actual Kummer MHS, through the proved rational quotient morphism. -/
theorem kummerUnitMHS_generatedBy :
    (kummerUnitMHS (ι:=ι)).GeneratedBy (kummerComputedMHS L) := by
  apply MHS.sys_generatedBy.mp
  exact (RSys.Subquotient.of_epi (MHS.sys_isHom.mpr (kummerPathQuotient_isHom L))
    (kummerPathQuotient_surjective (ι:=ι))).generatedBy

/-- Every element of the real Tannakian MT group induces the expected action
on the actual rational quotient, with no extra naturality assumption. -/
theorem kummerComputedMHS_mt_path_compatible
    (g : (kummerComputedMHS L).MTAut ℂ) :
    (kummerPathQuotient (ι:=ι)).map (algebraMap ℚ ℂ) *
      ((kummerComputedMHS L).mtEval ℂ g).val =
      (g.atObj (kummerUnitMHS (ι:=ι)) (kummerUnitMHS_generatedBy L)).val *
        (kummerPathQuotient (ι:=ι)).map (algebraMap ℚ ℂ) := by
  exact g.natural (kummerPathQuotient (ι:=ι)) (kummerPathQuotient_isHom L)
    (MHS.GeneratedBy.refl _) (kummerUnitMHS_generatedBy L)

/-- Rational inclusion of one pure unit into the actual unit quotient. -/
def kummerUnitCoordinate (i : ι) : Matrix ι Unit ℚ := fun j _ ↦ if i=j then 1 else 0

theorem kummerUnitCoordinate_isHom (i : ι) :
    MHS.unit.IsHom (kummerUnitMHS (ι:=ι))
      ((kummerUnitCoordinate i).map (algebraMap ℚ ℂ)) := by
  apply MHS.isHom_iff.mpr
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩
  · intro t
    rw [MHS.unit_action]
    have hu : ((kummerUnitMHS (ι:=ι)).action t).val = 1 := by
      rw [kummerUnitMHS,MHS.step_action]
      simp [hodgeChar_apply]
    rw [hu]
    simp

/-- Every true tensor automorphism acts identically on this pure unit quotient,
by naturality against actual rational coordinate inclusions. -/
theorem kummerComputedMHS_mt_unit_action
    (g : (kummerComputedMHS L).MTAut ℂ) :
    g.atObj (kummerUnitMHS (ι:=ι)) (kummerUnitMHS_generatedBy L) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro j i
  have h := g.natural (kummerUnitCoordinate i) (kummerUnitCoordinate_isHom i)
    (MHS.unit_generatedBy _) (kummerUnitMHS_generatedBy L)
  rw [g.unit] at h
  simp only [Units.val_one,Matrix.mul_one] at h
  have he := congrArg (fun A : Matrix ι Unit ℂ ↦ A j ()) h
  have hp : (g.atObj (kummerUnitMHS (ι:=ι)) (kummerUnitMHS_generatedBy L)).val *
      (kummerUnitCoordinate i).map (algebraMap ℚ ℂ) =
      (kummerUnitCoordinate i).map (algebraMap ℚ ℂ) := h.symm
  have hej : ((kummerUnitCoordinate i).map (algebraMap ℚ ℂ)) j () =
      ((g.atObj (kummerUnitMHS (ι:=ι)) (kummerUnitMHS_generatedBy L)).val *
        (kummerUnitCoordinate i).map (algebraMap ℚ ℂ)) j () := he
  rw [show ((g.atObj (kummerUnitMHS (ι:=ι)) (kummerUnitMHS_generatedBy L)).val *
        (kummerUnitCoordinate i).map (algebraMap ℚ ℂ)) j () =
      ∑ k, (g.atObj (kummerUnitMHS (ι:=ι)) (kummerUnitMHS_generatedBy L)).val j k *
        ((kummerUnitCoordinate i).map (algebraMap ℚ ℂ)) k () from Matrix.mul_apply ..] at hej
  have hh : (g.atObj (kummerUnitMHS (ι:=ι)) (kummerUnitMHS_generatedBy L)).val j i =
      if i=j then 1 else 0 := by simpa [kummerUnitCoordinate] using hej.symm
  rw [hh]
  change (if i=j then (1:ℂ) else 0)=(1 : Matrix ι ι ℂ) j i
  rw [Matrix.one_apply]
  simp [eq_comm]

/-- Every genuine MT tensor automorphism fixes all original path coordinates
of the actual Kummer MHS. No triangular-group containment is postulated. -/
theorem kummerComputedMHS_mt_fixes_paths
    (g : (kummerComputedMHS L).MTAut ℂ) (v : Option ι → ℂ) (i : ι) :
    (((kummerComputedMHS L).mtEval ℂ g).val *ᵥ v) (some i) = v (some i) := by
  have h := kummerComputedMHS_mt_path_compatible L g
  rw [kummerComputedMHS_mt_unit_action] at h
  simp only [Units.val_one,Matrix.one_mul] at h
  have hv := congrArg (fun A : Matrix ι (Option ι) ℂ ↦ A *ᵥ v) h
  rw [← Matrix.mulVec_mulVec,kummerPathQuotient_mulVec,kummerPathQuotient_mulVec] at hv
  exact congrFun hv i

/-- The genuine Tannakian MT representation is contained in the full affine
Tate-by-translation matrix group. This is derived, not postulated. -/
theorem kummerComputedMHS_mt_affine_action
    (g : (kummerComputedMHS L).MTAut ℂ) :
    ∃ (t : ℂ) (u : ι → ℂ), t≠0 ∧ ∀ v : Option ι → ℂ,
      (((kummerComputedMHS L).mtEval ℂ g).val *ᵥ v) none =
        t*v none+∑ i, u i*v (some i) := by
  let A := ((kummerComputedMHS L).mtEval ℂ g).val
  refine ⟨A none none,fun i ↦ A none (some i),?_,?_⟩
  · intro ht
    have hv : A *ᵥ Pi.single none (1:ℂ)=0 := by
      funext j
      cases j with
      | none => simpa [A,Matrix.mulVec,dotProduct,Pi.single_apply] using ht
      | some i => exact kummerComputedMHS_mt_fixes_paths L g (Pi.single none 1) i
    have hi := Matrix.mulVec_injective_of_isUnit ((kummerComputedMHS L).mtEval ℂ g).isUnit
    have hzero : A *ᵥ (0 : Option ι → ℂ)=0 := by simp
    have he := hi (hv.trans hzero.symm)
    have hf := congrFun he none
    simpa using hf
  · intro v
    change (A *ᵥ v) none = _
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_option]

/-- Containment of the actual rational-algebraic MT group itself, not just
of a chosen tensor automorphism, in the affine Tate-by-translation group. -/
theorem kummerComputedMHS_mt_group_affine (g : GL (Option ι) ℂ)
    (hg : g ∈ (kummerComputedMHS L).mt) :
    (∀ v : Option ι → ℂ, ∀ i, (g.val *ᵥ v) (some i)=v (some i)) ∧
      ∃ (t : ℂ) (u : ι → ℂ), t≠0 ∧ ∀ v : Option ι → ℂ,
        (g.val *ᵥ v) none=t*v none+∑ i, u i*v (some i) := by
  have hr : g ∈ Set.range ((kummerComputedMHS L).mtEval ℂ) := by
    rw [MHS.MTAut.range_eval_complex]
    exact hg
  obtain ⟨a,rfl⟩ := hr
  exact ⟨kummerComputedMHS_mt_fixes_paths L a,kummerComputedMHS_mt_affine_action L a⟩

/-- The actual MT group surjects onto the Tate multiplicative group, using
its genuine Hodge torus rather than a postulated projection-surjectivity law. -/
theorem kummerComputedMHS_mt_tate_surjective (s : ℂˣ) :
    ∃ g : GL (Option ι) ℂ, g ∈ (kummerComputedMHS L).mt ∧ g.val none none=(s:ℂ) := by
  let t : HT := (s⁻¹,1)
  refine ⟨(kummerComputedMHS L).action t,(kummerComputedMHS L).action_mem_mt t,?_⟩
  rw [kummerComputedMHS_action_matrix]
  simp [hodgeChar_apply,t,Units.ne_zero]

end Bertrand325
