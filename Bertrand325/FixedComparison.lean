module

public import Bertrand325.ComparisonDiscrepancy
public import Bertrand325.HodgeSpecialization
public import Bertrand325.OrdinaryTangent
public import Bertrand325.SubgroupTangent
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Scalar

@[expose] public noncomputable section

namespace Bertrand325

open Filter Matrix MvPolynomial
open scoped Topology
open OAI.NumberTheory.Transcendence.Groups

local notation "ℚbar" => algebraicClosure ℚ ℂ

/-- The tangent map of the discrepancy on the ordinary algebraic locus of
the full framed point. It takes values in the tangent at the group identity. -/
def fixedComparisonDifferential {ι β n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (base : β → ι) (frame : n → n → ι)
    (comparison : (β → ℂ) → GL n ℂ) (p : ι → ℂ) :
    ZTangent (ordinaryComplexPoint (k := ℚbar) p) →ₗ[ℂ] ZTangent (1 : GL n ℂ) :=
  (ZTangent.glEquiv (1 : GL n ℂ)).symm.toLinearMap.comp
    (analyticDifferentialOnAffineTangent (V := n → n → ℂ) Subtype.val
      (fun q i j => comparisonDiscrepancy base frame comparison q i j))

/-- Ordinary specialization of the isolated graph argument. The supplied
lifting statement is applied at a fixed moderate point. The submersion
statement concerns its actual discrepancy differential and the actual
stabilizer of the marked Hodge germ on the ordinary base locus. -/
theorem fixedComparison_trdeg_of_lifting_and_submersion
    {ι β n E J : Type} [Fintype ι] [Fintype β] [Fintype n] [DecidableEq n]
    {l : Filter J} {u : J → ℝ} (hu : Tendsto u l atTop)
    (base : β → ι) (hbase : Function.Injective base) (frame : n → n → ι)
    (comparison : (β → ℂ) → GL n ℂ) (M : (β → ℂ) → MHS n)
    (tests : Set TensorExpr) {p : ι → ℂ} {G : Set (ι → ℂ)}
    (P : E → MvPolynomial ι ℚbar) (s : Finset E)
    (hp : ∀ i ∈ s, aeval p (P i) = 0)
    (hiso : ∀ᶠ w in 𝓝 p, w ∈ G → (∀ i ∈ s, aeval w (P i) = 0) → w = p)
    (hLift : comparisonModerate l u (fun _ => p) →
      ∃ q : J → (ι → ℂ), negligibleAtOne l u (fun j => dist (q j) p) ∧
        (∀ᶠ j in l, q j ∈ G) ∧ comparisonHasGap l u q)
    (hSubmersion : comparisonHasGap l u (fun _ => p) →
      comparisonHasGap l u (fun _ => p ∘ base) →
      (fixedComparisonDifferential base frame comparison p).range =
        ordinarySubgroupTangent (germGenericMT M
          (OrdinaryComplexLocus ℚbar (p ∘ base)) (p ∘ base) tests)) :
    zdim ((M (p ∘ base)).mt : Set (GL n ℂ)) ≤
      (Algebra.trdeg ℚbar (IntermediateField.adjoin ℚbar (Set.range p))).toNat := by
  obtain ⟨q, hdist, hG, hgap⟩ := hLift (comparisonModerate_const hu p)
  have hgapP := comparisonHasGap_of_isolatedGraph_lift hu G P s hp hiso hdist hG hgap
  have hgapBase := comparisonHasGap_project hbase hgapP
  have hrange := hSubmersion hgapP hgapBase
  let x := p ∘ base
  let S := OrdinaryComplexLocus ℚbar x
  let H := germGenericMT M S x tests
  have hx : x ∈ S := (ordinaryComplexPoint (k := ℚbar) x).2
  let f := fixedComparisonDifferential base frame comparison p
  let g : ZTangent (ordinaryComplexPoint (k := ℚbar) p) →ₗ[ℂ] ordinarySubgroupTangent H :=
    f.codRestrict _ (fun v => hrange ▸ LinearMap.mem_range_self f v)
  have hg : Function.Surjective g := by
    intro v
    have hv : v.val ∈ f.range := hrange.symm ▸ v.2
    obtain ⟨t, ht⟩ := hv
    exact ⟨t, Subtype.ext ht⟩
  refine (zdim_mt_le_zdim_germGenericMT M hx tests).trans ?_
  rw [← finrank_ordinarySubgroupTangent (germGenericMT_zClosed M S x tests)]
  exact ordinaryComparisonTarget_finrank_le_trdeg p g hg

end Bertrand325
