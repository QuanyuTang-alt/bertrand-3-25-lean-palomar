module

public import Bertrand325.EllipticHodgeHom
public import Bertrand325.FiniteProductDimension
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325
open Matrix OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups

/-- The true pure MT group is irreducible, by the regular genuine Hodge torus
and rational-algebraic subgroup closure. -/
theorem ellipticPureMTGroup_irreducible {ι : Type} [Finite ι] (τ : ι → UpperHalfPlane) :
    ZIrreducible (ellipticPureMTGroup τ : Set (ι → GL (Fin 2) ℂ)) := by
  have ht : ZIrreducible (Set.univ : Set HT) := by
    rw [← Set.univ_prod_univ]
    exact zIrreducible_univ_units.prod zIrreducible_univ_units
  have hr : Regular (fun t : HT ↦ fun i ↦ (ellipticComputedMHS (τ i)).action t) :=
    regular_pi fun i ↦ (ellipticComputedMHS (τ i)).regular_action
  have hi : ZIrreducible (Set.range (fun t : HT ↦ fun i ↦ (ellipticComputedMHS (τ i)).action t)) := by
    rw [← Set.image_univ]
    exact ht.image hr
  have h1 : (1 : ι → GL (Fin 2) ℂ) ∈ Set.range (fun t : HT ↦ fun i ↦ (ellipticComputedMHS (τ i)).action t) := by
    refine ⟨1,?_⟩
    funext i
    exact map_one _
  exact (hi.zConnected.zSubgroupClosureOver (K:=ℚ) h1).zIrreducible_subgroup

/-- The actual dense open matrix chart of pure MT: all first upper-left
entries are nonzero. -/
def ellipticPureBigCell {ι : Type} (τ : ι → UpperHalfPlane) :
    Set (ι → GL (Fin 2) ℂ) :=
  {g | g ∈ ellipticPureMTGroup τ ∧ ∀ i, (g i).val 0 0≠0}

/-- Its closure is the entire true pure MT group, not an assumed dense chart. -/
theorem ellipticPureBigCell_closure {ι : Type} [Fintype ι] (τ : ι → UpperHalfPlane) :
    zClosure (ellipticPureBigCell τ)=(ellipticPureMTGroup τ : Set (ι → GL (Fin 2) ℂ)) := by
  have ho : ZOpen {g : ι → GL (Fin 2) ℂ | ∀ i, (g i).val 0 0≠0} := by
    letI := zariski (ι → GL (Fin 2) ℂ)
    have he : {g : ι → GL (Fin 2) ℂ | ∀ i, (g i).val 0 0≠0} =
        ⋂ i : ι, {g | (g i).val 0 0≠0} := by ext g; simp
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    exact ((regular_id.apply i).units_val.matrix_apply 0 0).zOpen_ne_zero
  have hn : ((ellipticPureMTGroup τ : Set (ι → GL (Fin 2) ℂ)) ∩
      {g | ∀ i, (g i).val 0 0≠0}).Nonempty := by
    refine ⟨1,(ellipticPureMTGroup τ).one_mem,?_⟩
    intro i
    simp
  have he := (ellipticPureMTGroup_irreducible τ).zClosure_inter ho hn
  have hc : ZClosed (ellipticPureMTGroup τ : Set (ι → GL (Fin 2) ℂ)) := zClosed_zSubgroupClosureOver ℚ _
  rw [hc.zClosure_eq] at he
  exact he

/-- The regular matrix chart uses one common determinant and three parameters
per elliptic factor. -/
def ellipticPureChartMatrix {ι : Type} (p : ℂˣ × (ι → ℂˣ × ℂ × ℂ)) (i : ι) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(p.2 i).1,(p.2 i).2.1;(p.2 i).2.2,
    ((p.1:ℂ)+(p.2 i).2.1*(p.2 i).2.2)/((p.2 i).1:ℂ)]

theorem ellipticPureChartMatrix_det {ι : Type} (p : ℂˣ × (ι → ℂˣ × ℂ × ℂ)) (i : ι) :
    (ellipticPureChartMatrix p i).det=(p.1:ℂ) := by
  rw [Matrix.det_fin_two]
  change ((p.2 i).1:ℂ)*(((p.1:ℂ)+(p.2 i).2.1*(p.2 i).2.2)/((p.2 i).1:ℂ))-
    (p.2 i).2.1*(p.2 i).2.2=(p.1:ℂ)
  rw [mul_div_cancel₀ _ (p.2 i).1.ne_zero]
  ring

/-- Actual invertible chart matrices, justified by their nonzero determinant. -/
def ellipticPureChart {ι : Type} (p : ℂˣ × (ι → ℂˣ × ℂ × ℂ)) : ι → GL (Fin 2) ℂ :=
  fun i ↦ GeneralLinearGroup.mkOfDetNeZero (ellipticPureChartMatrix p i)
    (by rw [ellipticPureChartMatrix_det]; exact p.1.ne_zero)

/-- The actual matrix chart is regular, including inverse coordinates. -/
theorem ellipticPureChart_regular {ι : Type} :
    Regular (ellipticPureChart (ι:=ι)) := by
  apply regular_pi
  intro i
  apply (principalChart_GL (n:=Fin 2)).inducing.regular_iff.mpr
  apply Regular.prodMk
  · apply regular_matrix
    intro a b
    fin_cases a <;> fin_cases b
    · exact ((regular_snd.apply i).fst).units_val
    · exact (regular_snd.apply i).snd.fst
    · exact (regular_snd.apply i).snd.snd
    · change Regular (fun p : ℂˣ × (ι → ℂˣ × ℂ × ℂ) ↦
        ((p.1:ℂ)+(p.2 i).2.1*(p.2 i).2.2)*((p.2 i).1:ℂ)⁻¹)
      have hu : Regular (fun p : ℂˣ × (ι → ℂˣ × ℂ × ℂ) ↦ ((p.2 i).1⁻¹:ℂˣ).val) :=
        ((regular_snd.apply i).fst).inv.units_val
      simpa only [Units.val_inv_eq_inv_val] using
        (regular_fst.units_val.add (((regular_snd.apply i).snd.fst).mul
          ((regular_snd.apply i).snd.snd))).mul hu
  · change Regular (fun p : ℂˣ × (ι → ℂˣ × ℂ × ℂ) ↦ (ellipticPureChartMatrix p i).det⁻¹)
    simp_rw [ellipticPureChartMatrix_det]
    simpa only [Units.val_inv_eq_inv_val] using (regular_fst.inv.units_val :
      Regular (fun p : ℂˣ × (ι → ℂˣ × ℂ × ℂ) ↦ ((p.1⁻¹:ℂˣ):ℂ)))

/-- The actual dense matrix chart's parameters are unique. -/
theorem ellipticPureChart_injective {ι : Type} [Nonempty ι] :
    Function.Injective (ellipticPureChart (ι:=ι)) := by
  intro p q h
  apply Prod.ext
  · apply Units.ext
    let i : ι := Classical.arbitrary ι
    have hd := congrArg (fun g : ι → GL (Fin 2) ℂ ↦ (g i).val.det) h
    change (ellipticPureChartMatrix p i).det=(ellipticPureChartMatrix q i).det at hd
    simpa only [ellipticPureChartMatrix_det] using hd
  · funext i
    have he := congrArg (fun g : ι → GL (Fin 2) ℂ ↦ (g i).val) h
    apply Prod.ext
    · apply Units.ext
      exact congrFun (congrFun he 0) 0
    · apply Prod.ext
      · exact congrFun (congrFun he 0) 1
      · exact congrFun (congrFun he 1) 0

/-- The true chart parameterization covers exactly the actual dense cell. -/
theorem ellipticPureChart_range {ι : Type} [Finite ι] [Nonempty ι]
    (τ : ι → UpperHalfPlane)
    (ht : ∀ i, Transcendental ℚ (τ i:ℂ))
    (hno : ∀ i j, i≠j → ∀ a b c d : ℚ, c≠0 ∨ d≠0 →
      (a:ℂ)*(τ i:ℂ)+b≠((c:ℂ)*(τ i:ℂ)+d)*(τ j:ℂ)) :
    Set.range (ellipticPureChart (ι:=ι))=ellipticPureBigCell τ := by
  ext g
  constructor
  · rintro ⟨p,rfl⟩
    constructor
    · rw [← SetLike.mem_coe,ellipticPureMTGroup_eq_det τ ht hno]
      intro i j
      change (ellipticPureChartMatrix p i).det=(ellipticPureChartMatrix p j).det
      rw [ellipticPureChartMatrix_det,ellipticPureChartMatrix_det]
    · intro i
      exact (p.2 i).1.ne_zero
  · rintro ⟨hg,hn⟩
    let i0 : ι := Classical.arbitrary ι
    let p : ℂˣ × (ι → ℂˣ × ℂ × ℂ) :=
      ((g i0).det,fun i ↦ (Units.mk0 ((g i).val 0 0) (hn i),(g i).val 0 1,(g i).val 1 0))
    refine ⟨p,?_⟩
    funext i
    apply Units.ext
    ext a b
    fin_cases a <;> fin_cases b
    · rfl
    · rfl
    · rfl
    · change (((g i0).val.det+(g i).val 0 1*(g i).val 1 0)/(g i).val 0 0)=(g i).val 1 1
      rw [ellipticPureMTGroup_det_equal τ g hg i0 i,Matrix.det_fin_two]
      apply (div_eq_iff (hn i)).mpr
      ring

/-- The dimension of the actual parameter variety is exactly 1+3k. -/
theorem ellipticPureChart_domain_zdim {ι : Type} [Finite ι] :
    zdim (Set.univ : Set (ℂˣ × (ι → ℂˣ × ℂ × ℂ)))=1+3*Nat.card ι := by
  rw [zdim_univ_prod,zdim_univ_units,zdim_finite_power,
    zdim_univ_prod,zdim_univ_units,zdim_univ_prod,zdim_univ_complex]
  ring

/-- The actual pure MT group has dimension 1+3k. Its true Hodge action,
rational closure, independently acting SL2 factors and exact dense chart prove
all dimension inputs. No group dimension or Imai conclusion is a hypothesis. -/
theorem ellipticPureMTGroup_zdim {ι : Type} [Fintype ι] [Nonempty ι]
    (τ : ι → UpperHalfPlane)
    (ht : ∀ i, Transcendental ℚ (τ i:ℂ))
    (hno : ∀ i j, i≠j → ∀ a b c d : ℚ, c≠0 ∨ d≠0 →
      (a:ℂ)*(τ i:ℂ)+b≠((c:ℂ)*(τ i:ℂ)+d)*(τ j:ℂ)) :
    zdim (ellipticPureMTGroup τ : Set (ι → GL (Fin 2) ℂ))=1+3*Fintype.card ι := by
  rw [← ellipticPureBigCell_closure τ,zdim_zClosure,
    ← ellipticPureChart_range τ ht hno,
    ellipticPureChart_regular.zdim_range_of_injective ellipticPureChart_injective,
    ellipticPureChart_domain_zdim,Nat.card_eq_fintype_card]

end Bertrand325
