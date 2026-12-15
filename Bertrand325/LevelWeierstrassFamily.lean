module

public import Bertrand325.EllipticLevelAnchor
public import Bertrand325.ProductWeierstrassFamily

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial
open OAI.NumberTheory.Transcendence
open IteratedPeriods PeriodBounds.MarkedSystems
open scoped UpperHalfPlane

variable {κ : Type} [Fintype κ]
variable (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]

theorem exists_ellipticLevelLatticeAnchor (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ) :
    let a : κ → ℂ := fun i => (periodCubic (nomePeriodPair (τ i))).a₄
    let b : κ → ℂ := fun i => (periodCubic (nomePeriodPair (τ i))).a₆
    ∃ p : complexPolynomialOpen (ellipticLevelOpenPolynomial E κ),
      ∀ i, let f := affinePolynomialOpenPoint (ellipticLevelOpenPolynomial E κ) p.1 p.2
        (f (ellipticLevelCoefficient I i 0), f (ellipticLevelCoefficient I i 1)) = (a i, b i) := by
  dsimp only
  apply exists_ellipticLevelAnchor I hI
  intro i
  let p := ellipticProductAnchor (E := E) τ
  have hp : aeval p.1 (ellipticProductDiscriminant E κ) ≠ 0 := p.2
  rw [ellipticProductDiscriminant_aeval] at hp
  exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)

/-- The level base anchored at the normalized lattice cubics. -/
def ellipticLevelHall (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ) : Hall :=
  polynomialOpenHall E (ellipticLevelOpenPolynomial E κ) ellipticLevelOpenPolynomial_ne_zero
    (exists_ellipticLevelLatticeAnchor E I hI τ).choose

theorem ellipticLevelHall_coefficients (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ) (i : κ) :
    let H := ellipticLevelHall E I hI τ
    (H.a (ellipticLevelCoefficient I i 0), H.a (ellipticLevelCoefficient I i 1)) =
      ((periodCubic (nomePeriodPair (τ i))).a₄, (periodCubic (nomePeriodPair (τ i))).a₆) :=
  (exists_ellipticLevelLatticeAnchor E I hI τ).choose_spec i

theorem ellipticLevelBase_two_isUnit : IsUnit (2 : EllipticLevelBase E κ) := by
  have h : IsUnit (2 : E) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_ofNat] using h.map (algebraMap E (EllipticLevelBase E κ))

/-- The pointed affine Weierstrass family of each factor over the common
level base. -/
def levelWeierstrassCompactification (I : E) (hI : I ^ 2 = -1) (τ : κ → ℍ) (i : κ) :
    AffineCompactification (ellipticLevelHall E I hI τ).A :=
  weierstrassAffineCompactification (ellipticLevelCoefficient I i 0) (ellipticLevelCoefficient I i 1)
    (ellipticLevelBase_two_isUnit E) (ellipticLevelCoefficient_discriminant_isUnit I hI i)

def levelWeierstrassGraphCoordinate (I : E) (hI : I ^ 2 = -1) :
    Option (κ × Fin 2) ⊕ (κ × Fin 3) → EllipticLevelBase E κ :=
  Sum.elim (affinePolynomialOpenCoord (ellipticLevelOpenPolynomial E κ))
    (fun ij => weierstrassGraphCoordinate
      (ellipticLevelCoefficient I ij.1 0) (ellipticLevelCoefficient I ij.1 1)
      (ellipticLevelBase_two_isUnit E) (ellipticLevelCoefficient_discriminant_isUnit I hI ij.1) ij.2)

theorem levelWeierstrassGraphCoordinate_adjoin (I : E) (hI : I ^ 2 = -1) :
    Algebra.adjoin E (Set.range (levelWeierstrassGraphCoordinate (κ := κ) E I hI)) = ⊤ := by
  apply top_unique
  rw [← affinePolynomialOpenCoord_adjoin (ellipticLevelOpenPolynomial E κ)]
  apply Algebra.adjoin_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨.inl i, rfl⟩

end Bertrand325
