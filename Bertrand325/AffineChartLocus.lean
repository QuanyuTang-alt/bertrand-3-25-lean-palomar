module

public import Bertrand325.OrdinaryTangent

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial

/-- If the coordinate functions generate an affine ring over the ground
field, the ordinary Zariski locus of any point stays in that affine chart
after extending the coefficient field. -/
theorem ordinaryLocus_subset_affineChart {k K A ι : Type} [Field k] [Field K]
    [CommRing A] [Algebra k K] [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ]
    [Algebra k A] [Finite ι]
    (coordinate : ι → A) (hgen : Function.Surjective (aeval (R := k) coordinate))
    (x : A →ₐ[k] ℂ) :
    OrdinaryComplexLocus K (x ∘ coordinate) ⊆
      Set.range (fun y : A →ₐ[k] ℂ => y ∘ coordinate) := by
  intro v hv
  let e := aeval (R := k) coordinate
  let I := RingHom.ker e.toRingHom
  have hker : I ≤ RingHom.ker (aeval (R := k) v).toRingHom := by
    intro f hf
    have heval : aeval (R := k) (x ∘ coordinate) = x.comp e := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [e]
    have hx : aeval (R := k) (x ∘ coordinate) f = 0 := by
      rw [heval, AlgHom.comp_apply, show e f = 0 from hf, map_zero]
    let P := MvPolynomial.map (algebraMap k K) f
    have hevalMap (v : ι → ℂ) : aeval (R := K) v P = aeval (R := k) v f := by
      simp only [P, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq k K ℂ]
    have hP : P ∈ relationIdeal (R := K) (x ∘ coordinate) := by
      change aeval (x ∘ coordinate) P = 0
      rwa [hevalMap]
    have hz : aeval (R := K) v P = 0 := hv _ hP
    change aeval v f = 0
    rwa [hevalMap] at hz
  let q := Ideal.quotientKerAlgEquivOfSurjective hgen
  let y : A →ₐ[k] ℂ := (Ideal.Quotient.liftₐ I (aeval v) hker).comp q.symm.toAlgHom
  refine ⟨y, funext fun i => ?_⟩
  have hi : q.symm (coordinate i) = Ideal.Quotient.mk I (X i) := by
    apply q.injective
    rw [q.apply_symm_apply]
    exact (aeval_X coordinate i).symm
  change (Ideal.Quotient.liftₐ I (aeval v) hker) (q.symm (coordinate i)) = v i
  rw [hi]
  exact aeval_X v i

end Bertrand325
