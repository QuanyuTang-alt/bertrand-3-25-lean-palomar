module
public import Bertrand325.TensorSeparation
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Bertrand325

/-- A surjective morphism of finite-type domains over a field cannot have a
nonzero kernel when the transcendence degrees agree. -/
theorem injective_of_surjective_of_trdeg_eq {k A B : Type} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra k B]
    (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (hdim : Algebra.trdeg k A = Algebra.trdeg k B) : Function.Injective f := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k B
  have hcard : Cardinal.mk s < Cardinal.aleph0 := by
    rw [hs.cardinalMk_eq_trdeg, ← hdim]
    exact trdeg_lt_aleph0_of_finiteType
  letI : Finite s := Cardinal.mk_lt_aleph0_iff.mp hcard
  let x : s → A := fun i => Function.surjInv hf i.val
  have hx : f ∘ x = fun i : s => i.val := by
    funext i
    exact Function.rightInverse_surjInv hf i.val
  have hxi : AlgebraicIndependent k x := .of_comp f (hx ▸ hs.1)
  have hxb : IsTranscendenceBasis k x :=
    hxi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [hdim, ← hs.cardinalMk_eq_trdeg])
  let R := Algebra.adjoin k (Set.range x)
  let g : R →ₐ[k] B := f.comp R.val
  letI : Algebra R B := g.toAlgebra
  letI : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  have hg : Function.Injective g := by
    intro a b hab
    obtain ⟨p, rfl⟩ := hxi.aevalEquiv.surjective a
    obtain ⟨q, rfl⟩ := hxi.aevalEquiv.surjective b
    apply congrArg hxi.aevalEquiv
    apply hs.1
    have hpq : MvPolynomial.aeval (f ∘ x) p = MvPolynomial.aeval (f ∘ x) q := by
      simpa [g, AlgHom.comp_apply, MvPolynomial.comp_aeval_apply,
        AlgebraicIndependent.aevalEquiv_apply_coe, Function.comp_def] using hab
    simpa [hx] using hpq
  let fR : A →ₐ[R] B := { f.toRingHom with commutes' := fun _ => rfl }
  letI : Algebra.IsAlgebraic R A := hxb.isAlgebraic
  exact injective_of_algebraic_over_injective_base fR hg

/-- For a prime candidate ideal, agreement of transcendence degrees makes
containment in the actual evaluation kernel an equality. -/
theorem relationIdeal_eq_of_prime_of_trdeg_eq {k A ι : Type} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] [Finite ι]
    (v : ι → A) (I : Ideal (MvPolynomial ι k)) [I.IsPrime]
    (hI : I ≤ RingHom.ker (MvPolynomial.aeval (R := k) v).toRingHom)
    (hdim : Algebra.trdeg k (MvPolynomial ι k ⧸ I) =
      Algebra.trdeg k (MvPolynomial.aeval (R := k) v).range) :
    RingHom.ker (MvPolynomial.aeval (R := k) v).toRingHom = I := by
  let e := (MvPolynomial.aeval (R := k) v).rangeRestrict
  have he : I ≤ RingHom.ker e := by
    intro p hp
    change e p = 0
    apply Subtype.ext
    exact hI hp
  let f : (MvPolynomial ι k ⧸ I) →ₐ[k] (MvPolynomial.aeval (R := k) v).range :=
    Ideal.Quotient.liftₐ I e he
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨p, hp⟩ := (MvPolynomial.aeval (R := k) v).rangeRestrict_surjective y
    exact ⟨Ideal.Quotient.mk I p, hp⟩
  have hinj := injective_of_surjective_of_trdeg_eq f hf hdim
  apply le_antisymm ?_ hI
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  change e p = f 0
  rw [map_zero]
  apply Subtype.ext
  exact hp

end Bertrand325
