module

public import Bertrand325.EllipticComparisonMHS
public import OAI.NumberTheory.Transcendence.MixedTate.Plane.Dense
public import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open Matrix OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups

/-- A true rational Hodge intertwiner transports the actual invariant
 differential's Hodge line to the target's actual Hodge line. -/
theorem ellipticHodgeHom_period_relation (τ σ : UpperHalfPlane)
    (f : Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ t : HT, f*((ellipticComputedMHS τ).action t).val =
      ((ellipticComputedMHS σ).action t).val*f) :
    -(f 0 0)*(τ:ℂ)+f 0 1+(σ:ℂ)*(-(f 1 0)*(τ:ℂ)+f 1 1)=0 := by
  let v : Fin 2 → ℂ := ![-(τ:ℂ),1]
  have hv : v ∈ (ellipticComputedMHS τ).piece (0,-1) := by
    rw [ellipticComputedMHS_piece_right]
    change -(τ:ℂ)+(τ:ℂ)*1=0
    ring
  have hm : ∀ i, ((ellipticComputedMHS τ).piece i).map f.mulVecLin ≤
      (ellipticComputedMHS σ).piece i :=
    ((ellipticComputedMHS τ).map_piece_iff (ellipticComputedMHS σ)).mpr hf
  have hfv : f*ᵥ v ∈ (ellipticComputedMHS σ).piece (0,-1) := hm _ ⟨v,hv,rfl⟩
  rw [ellipticComputedMHS_piece_right] at hfv
  change (f*ᵥ v) 0+(σ:ℂ)*(f*ᵥ v) 1=0 at hfv
  simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,v,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons,mul_one,mul_neg,neg_mul] using hfv

/-- Source non-CM condition follows from transcendence of τ: every actual
rational Hodge endomorphism is scalar, proved by its quadratic period relation. -/
theorem ellipticHodgeHom_scalar (τ : UpperHalfPlane) (ht : Transcendental ℚ (τ:ℂ))
    (f : Matrix (Fin 2) (Fin 2) ℂ) (hr : IsRationalPoint ℚ f)
    (hf : ∀ t : HT, f*((ellipticComputedMHS τ).action t).val =
      ((ellipticComputedMHS τ).action t).val*f) :
    ∃ c : ℂ, f=c • 1 := by
  obtain ⟨A,rfl⟩ := isRationalPoint_matrix_iff_range.mp hr
  have hrel := ellipticHodgeHom_period_relation τ τ (A.map (algebraMap ℚ ℂ)) hf
  let P : Polynomial ℚ := Polynomial.C (-A 1 0)*Polynomial.X^2+
    Polynomial.C (A 1 1-A 0 0)*Polynomial.X+Polynomial.C (A 0 1)
  have he : Polynomial.aeval (τ:ℂ) P=0 := by
    simp only [P,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    simp only [Matrix.map_apply,map_neg,map_sub] at hrel ⊢
    linear_combination hrel
  have hz : P=0 := (transcendental_iff.mp ht) P he
  have h0 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hz
  have h1 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hz
  have h2 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) hz
  have ha01 : A 0 1=0 := by simpa [P] using h0
  have ha10 : A 1 0=0 := by simpa [P] using h2
  have ha11 : A 1 1=A 0 0 := by simpa [P,sub_eq_zero] using h1
  refine ⟨(A 0 0:ℂ),?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply,ha01,ha10,ha11,Matrix.one_apply]

/-- For distinct representative periods, the absence of rational
fractional-linear relations kills every actual rational Hodge homomorphism.
This is a proved producer, not a new hypothesis asserting nonisogeny. -/
theorem ellipticHodgeHom_zero (τ σ : UpperHalfPlane) (ht : Transcendental ℚ (τ:ℂ))
    (hno : ∀ a b c d : ℚ, c≠0 ∨ d≠0 →
      (a:ℂ)*(τ:ℂ)+b≠((c:ℂ)*(τ:ℂ)+d)*(σ:ℂ))
    (f : Matrix (Fin 2) (Fin 2) ℂ) (hr : IsRationalPoint ℚ f)
    (hf : ∀ t : HT, f*((ellipticComputedMHS τ).action t).val =
      ((ellipticComputedMHS σ).action t).val*f) : f=0 := by
  obtain ⟨A,rfl⟩ := isRationalPoint_matrix_iff_range.mp hr
  have hrel := ellipticHodgeHom_period_relation τ σ (A.map (algebraMap ℚ ℂ)) hf
  have hl : A 1 0=0 ∧ A 1 1=0 := by
    by_contra hn
    push_neg at hn
    have hnd : -A 1 0≠0 ∨ A 1 1≠0 := by
      by_cases h : A 1 0=0
      · exact Or.inr (hn h)
      · exact Or.inl (neg_ne_zero.mpr h)
    apply hno (A 0 0) (-A 0 1) (-A 1 0) (A 1 1) hnd
    change -(A 0 0:ℂ)*(τ:ℂ)+(A 0 1:ℂ)+
      (σ:ℂ)*(-(A 1 0:ℂ)*(τ:ℂ)+(A 1 1:ℂ))=0 at hrel
    simp only [Rat.cast_neg]
    linear_combination -hrel
  have hu : A 0 0=0 ∧ A 0 1=0 := by
    have he : Polynomial.aeval (τ:ℂ)
        (Polynomial.C (-A 0 0)*Polynomial.X+Polynomial.C (A 0 1))=0 := by
      simp only [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,map_neg]
      simpa only [Matrix.map_apply,hl.1,hl.2,map_zero,neg_zero,mul_zero,zero_mul,zero_add,add_zero] using hrel
    have hz := (transcendental_iff.mp ht) _ he
    have h0 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hz
    have h1 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hz
    constructor
    · simpa using h1
    · simpa using h0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply,hl.1,hl.2,hu.1,hu.2]

/-- Actual elliptic period systems form an independent family of Hodge planes
under the source analytic exclusions. The scalar/zero homomorphism conditions are
proved here from period equations, not supplied as hypotheses. -/
theorem ellipticComputedSys_independent {ι : Type} (τ : ι → UpperHalfPlane)
    (ht : ∀ i, Transcendental ℚ (τ i:ℂ))
    (hno : ∀ i j, i≠j → ∀ a b c d : ℚ, c≠0 ∨ d≠0 →
      (a:ℂ)*(τ i:ℂ)+b≠((c:ℂ)*(τ i:ℂ)+d)*(τ j:ℂ)) :
    OAI.NumberTheory.Transcendence.MixedTate.Plane.Independent (fun i ↦ ellipticComputedSys (τ i)) where
  planes := by
    refine ⟨fun t : HT ↦ (t.2⁻¹,t.1⁻¹),?_,?_⟩
    · intro t
      refine ⟨(t.2⁻¹,t.1⁻¹),?_⟩
      simp
    · intro i
      refine ⟨![-(τ i:ℂ),1],?_,?_,?_⟩
      · intro hz
        have hh := congrFun hz 1
        exact one_ne_zero hh
      · intro t
        change ((ellipticComputedMHS (τ i)).action (t.2⁻¹,t.1⁻¹)).val *ᵥ ![-(τ i:ℂ),1]=_
        simpa only [Units.val_inv_eq_inv_val,inv_inv] using
          (ellipticComputedMHS_eigenvectors (τ i) (t.2⁻¹,t.1⁻¹)).1
      · intro t
        have he : star (![-(τ i:ℂ),1] : Fin 2 → ℂ)=![-star (τ i:ℂ),1] := by
          funext k
          fin_cases k <;> simp
        rw [he]
        change ((ellipticComputedMHS (τ i)).action (t.2⁻¹,t.1⁻¹)).val *ᵥ ![-star (τ i:ℂ),1]=_
        simpa only [Units.val_inv_eq_inv_val,inv_inv] using
          (ellipticComputedMHS_eigenvectors (τ i) (t.2⁻¹,t.1⁻¹)).2
  hom i j f hr hf hn := by
    have hij : i=j := by
      by_contra hne
      apply hn
      exact ellipticHodgeHom_zero (τ i) (τ j) (ht i) (hno i j hne) f hr hf
    subst j
    exact ⟨rfl,ellipticHodgeHom_scalar (τ i) (ht i) f hr hf⟩

/-- Actual independent SL2 motions lie in every closed rational group containing
the family's genuine Hodge action; this consumes the proved plane producer. -/
theorem elliptic_actual_special_le {ι : Type} [Finite ι] (τ : ι → UpperHalfPlane)
    (ht : ∀ i, Transcendental ℚ (τ i:ℂ))
    (hno : ∀ i j, i≠j → ∀ a b c d : ℚ, c≠0 ∨ d≠0 →
      (a:ℂ)*(τ i:ℂ)+b≠((c:ℂ)*(τ i:ℂ)+d)*(τ j:ℂ))
    (G : Subgroup (ι → GL (Fin 2) ℂ)) (hc : IsClosed (SetLike.coe G))
    (hT : ∀ σ t, (fun i ↦ twist σ ((ellipticComputedMHS (τ i)).action t)) ∈ G) :
    OAI.NumberTheory.Transcendence.MixedTate.Plane.special ι ≤ G :=
  (ellipticComputedSys_independent τ ht hno).special_le hc hT

/-- The actual Hodge torus has precisely the common determinant character of
weight -1 homology, calculated from its genuine period eigenvectors. -/
theorem ellipticComputedMHS_action_det (τ : UpperHalfPlane) (t : HT) :
    ((ellipticComputedMHS τ).action t).val.det=(t.1:ℂ)⁻¹*(t.2:ℂ)⁻¹ := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := !![-(τ:ℂ),-star (τ:ℂ);1,1]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![(t.2:ℂ)⁻¹,0;0,(t.1:ℂ)⁻¹]
  have hc : C.det≠0 := by
    rw [show C.det= -(τ:ℂ)+star (τ:ℂ) by simp [C,Matrix.det_fin_two]]
    intro h
    apply elliptic_period_conj_ne τ
    linear_combination -h
  have he : ((ellipticComputedMHS τ).action t).val*C=C*D := by
    ext i j
    fin_cases j
    · have h := congrFun (ellipticComputedMHS_eigenvectors τ t).1 i
      fin_cases i <;> simpa [Matrix.mul_apply,C,D,Fin.sum_univ_two,mul_comm] using h
    · have h := congrFun (ellipticComputedMHS_eigenvectors τ t).2 i
      fin_cases i <;> simpa [Matrix.mul_apply,C,D,Fin.sum_univ_two,mul_comm] using h
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul] at hd
  have hr : ((ellipticComputedMHS τ).action t).val.det=D.det := by
    apply mul_right_cancel₀ hc
    exact hd.trans (mul_comm C.det D.det)
  rw [hr]
  simp [D,Matrix.det_fin_two,mul_comm]

/-- The true pure MT group of the finite family, including the common Tate
character, in the actual rational period coordinates. -/
def ellipticPureMTGroup {ι : Type} (τ : ι → UpperHalfPlane) :
    Subgroup (ι → GL (Fin 2) ℂ) :=
  zSubgroupClosureOver ℚ (Set.range (fun t : HT ↦ fun i ↦ (ellipticComputedMHS (τ i)).action t))

/-- The actual pure MT group satisfies equality of every determinant character;
this follows by rational-algebraic closure from the proved true Hodge action. -/
theorem ellipticPureMTGroup_det_equal {ι : Type} (τ : ι → UpperHalfPlane)
    (g : ι → GL (Fin 2) ℂ) (hg : g ∈ ellipticPureMTGroup τ) (i j : ι) :
    (g i).val.det=(g j).val.det := by
  let G : Subgroup (ι → GL (Fin 2) ℂ) := {
    carrier := {g | ∀ i j, (g i).val.det=(g j).val.det}
    one_mem' := by intro i j; simp
    mul_mem' := by intro g h hg hh i j; simp only [Pi.mul_apply,Units.val_mul,Matrix.det_mul]; rw [hg i j,hh i j]
    inv_mem' := by
      intro g hg i j
      change (g i)⁻¹.val.det=(g j)⁻¹.val.det
      have hi : ((g i)⁻¹).val.det=((g i).val.det)⁻¹ := by
        change ((g i).det⁻¹:ℂˣ).val=((g i).det.val)⁻¹
        exact Units.val_inv_eq_inv_val _
      have hj : ((g j)⁻¹).val.det=((g j).val.det)⁻¹ := by
        change ((g j).det⁻¹:ℂˣ).val=((g j).det.val)⁻¹
        exact Units.val_inv_eq_inv_val _
      rw [hi,hj,hg i j] }
  have hcl : ZClosed (G : Set (ι → GL (Fin 2) ℂ)) :=
    zClosed_setOf_forall fun i ↦ zClosed_setOf_forall fun j ↦
      (regular_id.apply i).units_val.matrix_det.zClosed_eq (regular_id.apply j).units_val.matrix_det
  have hrat : DefinedOver ℚ (G : Set (ι → GL (Fin 2) ℂ)) := by
    intro σ hσ g hg i j
    change (twist σ (g i)).val.det=(twist σ (g j)).val.det
    rw [show (twist σ (g i)).val=twist σ (g i).val from twist_gl_val σ (g i),
      show (twist σ (g j)).val=twist σ (g j).val from twist_gl_val σ (g j),
      ← twist_matrix_det,← twist_matrix_det,hg i j]
  have hm : ellipticPureMTGroup τ ≤ G := by
    apply zSubgroupClosureOver_minimal _ hcl hrat
    rintro _ ⟨t,rfl⟩ i j
    rw [ellipticComputedMHS_action_det,ellipticComputedMHS_action_det]
  exact hm hg i j

/-- Every independent SL2 factor lies in the actual pure MT group, derived
from its genuine Hodge action and rational-algebraic closure. -/
theorem ellipticPureMTGroup_special_le {ι : Type} [Finite ι] (τ : ι → UpperHalfPlane)
    (ht : ∀ i, Transcendental ℚ (τ i:ℂ))
    (hno : ∀ i j, i≠j → ∀ a b c d : ℚ, c≠0 ∨ d≠0 →
      (a:ℂ)*(τ i:ℂ)+b≠((c:ℂ)*(τ i:ℂ)+d)*(τ j:ℂ)) :
    OAI.NumberTheory.Transcendence.MixedTate.Plane.special ι ≤ ellipticPureMTGroup τ := by
  apply elliptic_actual_special_le τ ht hno
  · exact (zClosed_zSubgroupClosureOver ℚ _).isClosed_euclidean
  · intro σ t
    exact definedOver_zSubgroupClosureOver ℚ _ σ (fun x ↦ map_ratCast σ.toRingHom x)
      (subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self t))

/-- Exact pure MT group identification: every tuple with one common
nonzero determinant occurs. No pure group dimension or Imai premise is assumed. -/
theorem ellipticPureMTGroup_eq_det {ι : Type} [Finite ι] [Nonempty ι]
    (τ : ι → UpperHalfPlane)
    (ht : ∀ i, Transcendental ℚ (τ i:ℂ))
    (hno : ∀ i j, i≠j → ∀ a b c d : ℚ, c≠0 ∨ d≠0 →
      (a:ℂ)*(τ i:ℂ)+b≠((c:ℂ)*(τ i:ℂ)+d)*(τ j:ℂ)) :
    (ellipticPureMTGroup τ : Set (ι → GL (Fin 2) ℂ)) =
      {g | ∀ i j, (g i).val.det=(g j).val.det} := by
  apply Set.ext
  intro g
  constructor
  · intro hg
    exact ellipticPureMTGroup_det_equal τ g hg
  · intro hg
    let i0 : ι := Classical.arbitrary ι
    let d := (g i0).det
    let a := fun i ↦ (ellipticComputedMHS (τ i)).action (d⁻¹,1)
    have ha : a ∈ ellipticPureMTGroup τ :=
      subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self (d⁻¹,1))
    have hd (i : ι) : (a i).val.det=(g i).val.det := by
      rw [ellipticComputedMHS_action_det]
      simp only [Units.val_inv_eq_inv_val,inv_inv,Units.val_one,inv_one,mul_one]
      exact hg i0 i
    have hs : g*a⁻¹ ∈ OAI.NumberTheory.Transcendence.MixedTate.Plane.special ι := by
      apply OAI.NumberTheory.Transcendence.MixedTate.Plane.mem_special.mpr
      intro i
      change (g i*(a i)⁻¹).val.det=1
      rw [Units.val_mul,Matrix.det_mul]
      have hi : ((a i)⁻¹).val.det=((a i).val.det)⁻¹ := by
        change ((a i).det⁻¹:ℂˣ).val=((a i).det.val)⁻¹
        exact Units.val_inv_eq_inv_val _
      rw [hi,hd,mul_inv_cancel₀ (g i).det_ne_zero]
    have hm := (ellipticPureMTGroup τ).mul_mem ((ellipticPureMTGroup_special_le τ ht hno) hs) ha
    change g ∈ ellipticPureMTGroup τ
    simpa only [inv_mul_cancel_right] using hm

end Bertrand325
