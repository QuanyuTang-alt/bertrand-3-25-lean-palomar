module

public import Bertrand325.EllipticLevelAnchor
public import Bertrand325.AnalyticPeriodChart

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial
open scoped UpperHalfPlane

variable {E κ : Type} [Field E] [CharZero E] [Algebra E ℂ] [Fintype κ]

/-- The Weierstrass parameters of the level chart, extended polynomially
to the surrounding two coordinates of each factor. -/
def ellipticLevelRawInvariants (I : E) (p : κ × Fin 2 → ℂ) (i : κ) : ℂ × ℂ :=
  let y := p (i, 0) * p (i, 1)
  let z := p (i, 0) * (1 - p (i, 1) ^ 2) / (2 * algebraMap E ℂ I)
  let w := -(y ^ 2 + z ^ 2) / 3
  let u := w + y ^ 2
  let v := w + z ^ 2
  (-4 * (u * v + u * w + v * w), 4 * (u * v * w))

theorem ellipticLevelRawInvariants_analyticAt (I : E) (p : κ × Fin 2 → ℂ) (i : κ) :
    AnalyticAt ℂ (fun x => ellipticLevelRawInvariants I x i) p := by
  have ha (j : Fin 2) : AnalyticAt ℂ (fun x : κ × Fin 2 → ℂ => x (i, j)) p :=
    (ContinuousLinearMap.proj (i, j) : (κ × Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt p
  let y (q : κ × Fin 2 → ℂ) := q (i, 0) * q (i, 1)
  let z (q : κ × Fin 2 → ℂ) := q (i, 0) * (1 - q (i, 1) ^ 2) / (2 * algebraMap E ℂ I)
  let w (q : κ × Fin 2 → ℂ) := -(y q ^ 2 + z q ^ 2) / 3
  let u (q : κ × Fin 2 → ℂ) := w q + y q ^ 2
  let v (q : κ × Fin 2 → ℂ) := w q + z q ^ 2
  have hy : AnalyticAt ℂ y p := (ha 0).mul (ha 1)
  have hz : AnalyticAt ℂ z p := ((ha 0).mul (analyticAt_const.sub ((ha 1).pow 2))).div_const
  have hw : AnalyticAt ℂ w p := ((hy.pow 2).add (hz.pow 2)).neg.div_const
  have hu : AnalyticAt ℂ u p := hw.add (hy.pow 2)
  have hv : AnalyticAt ℂ v p := hw.add (hz.pow 2)
  exact (analyticAt_const.mul (((hu.mul hv).add (hu.mul hw)).add (hv.mul hw))).prod
    (analyticAt_const.mul ((hu.mul hv).mul hw))

theorem ellipticLevelRawInvariants_eval (I : E)
    (p : complexPolynomialOpen (ellipticLevelOpenPolynomial E κ)) (i : κ) :
    let ev := affinePolynomialOpenPoint (ellipticLevelOpenPolynomial E κ) p.1 p.2
    ellipticLevelRawInvariants I p.1 i =
      (-4 * ev (ellipticLevelCoefficient I i 0), -4 * ev (ellipticLevelCoefficient I i 1)) := by
  dsimp only
  have h := ellipticLevelCoefficient_at I p i
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg Prod.snd h
  unfold ellipticLevelRawInvariants
  apply Prod.ext
  · exact (congrArg ((-4 : ℂ) * ·) h₀).symm
  · convert (congrArg ((-4 : ℂ) * ·) h₁).symm using 1 <;> ring

/-- The product level chart carries holomorphic lattice periods through
the prescribed normalized marking of each central elliptic curve. -/
theorem exists_ellipticLevelAnalyticMarkings (I : E) (p : κ × Fin 2 → ℂ) (τ : κ → ℍ)
    (hp : ∀ i, ellipticLevelRawInvariants I p i =
      ((nomePeriodPair (τ i)).g₂, (nomePeriodPair (τ i)).g₃)) :
    ∃ V : Set (κ × Fin 2 → ℂ), IsOpen V ∧ p ∈ V ∧
      ∃ a : (κ × Fin 2 → ℂ) → κ → ℂ × ℂ,
        (∀ i, a p i = (1, (τ i : ℂ))) ∧
        (∀ x ∈ V, ∀ i, a x i ∈ markedPeriodDomain ∧
          periodLatticeCoordinateMap (a x i) = ellipticLevelRawInvariants I x i) ∧
        (∀ x ∈ V, ∀ i, AnalyticAt ℂ (fun q => a q i) x) ∧
        (∀ x ∈ V, ∀ i, AnalyticAt ℂ (fun q => markedPeriodMatrix (a q i)) x) := by
  choose U hU hb a ha hmap hcenter hParam han using fun i => exists_analyticMarkedPeriodChart (τ i)
  let V := (fun x i => ellipticLevelRawInvariants I x i) ⁻¹' Set.pi Set.univ U
  have hc : Continuous (fun (x : κ × Fin 2 → ℂ) i => ellipticLevelRawInvariants I x i) :=
    continuous_pi fun i => continuous_iff_continuousAt.mpr fun y =>
      (ellipticLevelRawInvariants_analyticAt I y i).continuousAt
  have hopen : IsOpen V := (isOpen_set_pi Set.finite_univ fun i _ => hU i).preimage hc
  have hpV : p ∈ V := by
    intro i _
    change ellipticLevelRawInvariants I p i ∈ U i
    rw [hp i]
    exact hb i
  refine ⟨V, hopen, hpV, fun x i => a i (ellipticLevelRawInvariants I x i), ?_, ?_, ?_, ?_⟩
  · intro i
    change a i (ellipticLevelRawInvariants I p i) = _
    rw [hp i]
    exact hcenter i
  · intro x hx i
    have hm : ellipticLevelRawInvariants I x i ∈ U i := hx i (Set.mem_univ i)
    exact ⟨ha i _ hm, hmap i _ hm⟩
  · intro x hx i
    have hm : ellipticLevelRawInvariants I x i ∈ U i := hx i (Set.mem_univ i)
    exact (hParam i _ hm).comp (f := fun q => ellipticLevelRawInvariants I q i)
      (ellipticLevelRawInvariants_analyticAt I x i)
  · intro x hx i
    have hm : ellipticLevelRawInvariants I x i ∈ U i := hx i (Set.mem_univ i)
    exact (han i _ hm).comp (f := fun q => ellipticLevelRawInvariants I q i)
      (ellipticLevelRawInvariants_analyticAt I x i)

end Bertrand325
