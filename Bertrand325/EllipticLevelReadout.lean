module

public import Bertrand325.EllipticLevelFamily
public import Bertrand325.EllipticLevelFiber
import Mathlib.Tactic

@[expose] public noncomputable section

namespace Bertrand325

open MvPolynomial

variable {E κ : Type} [Field E] [CharZero E] [Algebra E ℂ] [Fintype κ]

set_option maxHeartbeats 700000 in
theorem ellipticLevelPoint_sqrt (I : E) (i : κ) (f : EllipticLevelBase E κ →ₐ[E] ℂ) :
    let d := ellipticLevelOpenPolynomial E κ
    let z := fun j => f (affinePolynomialOpenCoord d (some (i, j)))
    let c := algebraMap E ℂ I
    let e := algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
    (fun j => f (e (ellipticLevelSqrtPolynomial I i j))) =
      ![z 0 * (1 + z 1 ^ 2) / 2, z 0 * z 1, z 0 * (1 - z 1 ^ 2) / (2 * c)] := by
  dsimp only
  let z := fun j => f (affinePolynomialOpenCoord (ellipticLevelOpenPolynomial E κ) (some (i, j)))
  have he : (f.comp (Algebra.algHom E (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ))) =
      aeval (fun j : κ × Fin 2 => f (affinePolynomialOpenCoord
        (ellipticLevelOpenPolynomial E κ) (some j))) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [aeval_X]
    rfl
  funext j
  have hj := DFunLike.congr_fun he (ellipticLevelSqrtPolynomial I i j)
  refine hj.trans ?_
  fin_cases j
  · change aeval _ (C ((2 : E)⁻¹) * X (i, 0) * (1 + X (i, 1) ^ 2)) =
      z 0 * (1 + z 1 ^ 2) / 2
    simp only [map_mul, map_add, map_pow, map_one, aeval_C, aeval_X, map_inv₀, map_ofNat]
    simp only [z, div_eq_mul_inv]
    ring
  · change aeval _ (X (i, 0) * X (i, 1)) = z 0 * z 1
    simp only [z, map_mul, aeval_X]
  · change aeval _ (C ((2 * I)⁻¹) * X (i, 0) * (1 - X (i, 1) ^ 2)) =
      z 0 * (1 - z 1 ^ 2) / (2 * algebraMap E ℂ I)
    simp only [map_mul, map_sub, map_pow, map_one, aeval_C, aeval_X, map_inv₀, map_ofNat]
    simp only [z, div_eq_mul_inv]
    ring

theorem ellipticLevelPoint_parameters (I : E) (hI : I ^ 2 = -1) (i : κ)
    (f : EllipticLevelBase E κ →ₐ[E] ℂ) :
    let d := ellipticLevelOpenPolynomial E κ
    let z := fun j => f (affinePolynomialOpenCoord d (some (i, j)))
    let c := algebraMap E ℂ I
    let e := algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
    let s := fun j => f (e (ellipticLevelSqrtPolynomial I i j))
    z 0 = s 0 + c * s 2 ∧ z 1 = s 1 / (s 0 + c * s 2) := by
  dsimp only
  let d := ellipticLevelOpenPolynomial E κ
  let z := fun j => f (affinePolynomialOpenCoord d (some (i, j)))
  let c := algebraMap E ℂ I
  let e := algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
  let s := fun j => f (e (ellipticLevelSqrtPolynomial I i j))
  have hc : c ≠ 0 := by
    intro hz
    have h := congrArg (algebraMap E ℂ) hI
    change (algebraMap E ℂ) (I ^ 2) = _ at h
    simp only [map_pow, map_neg, map_one, ← show c = algebraMap E ℂ I from rfl] at h
    simp [hz] at h
  have hz : z 0 ≠ 0 := ((ellipticLevelBase_factor_isUnit (E := E) i 0).map f).ne_zero
  have hs := ellipticLevelPoint_sqrt I i f
  change z 0 = s 0 + c * s 2 ∧ z 1 = s 1 / (s 0 + c * s 2)
  change s = ![z 0 * (1 + z 1 ^ 2) / 2, z 0 * z 1, z 0 * (1 - z 1 ^ 2) / (2 * c)] at hs
  rw [hs]
  change z 0 = z 0 * (1 + z 1 ^ 2) / 2 + c * (z 0 * (1 - z 1 ^ 2) / (2 * c)) ∧ _
  have hsplit : z 0 = z 0 * (1 + z 1 ^ 2) / 2 +
      c * (z 0 * (1 - z 1 ^ 2) / (2 * c)) := by
    field_simp
    ring
  refine ⟨hsplit, ?_⟩
  change z 1 = (z 0 * z 1) /
    (z 0 * (1 + z 1 ^ 2) / 2 + c * (z 0 * (1 - z 1 ^ 2) / (2 * c)))
  rw [← hsplit, mul_comm (z 0) (z 1), mul_div_cancel_right₀ _ hz]

theorem ellipticLevelPoint_torsion (I : E) (hI : I ^ 2 = -1) (i : κ)
    (f : EllipticLevelBase E κ →ₐ[E] ℂ) :
    let e := algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
    let s := fun j => f (e (ellipticLevelSqrtPolynomial I i j))
    let t := fun j => f (ellipticLevelTwoTorsion I i j)
    let a := f (ellipticLevelCoefficient I i 0)
    let b := f (ellipticLevelCoefficient I i 1)
    (∀ j, t j ^ 3 + a * t j + b = 0) ∧
      (s 0 ^ 2 = t 0 - t 1 ∧ s 1 ^ 2 = t 0 - t 2 ∧ s 2 ^ 2 = t 1 - t 2) := by
  dsimp only
  let t := fun j => f (ellipticLevelTwoTorsion I i j)
  have hs : t 0 + t 1 + t 2 = 0 := by
    simpa only [t, map_add, map_zero] using congrArg f (ellipticLevelTwoTorsion_sum I i)
  have ha : f (ellipticLevelCoefficient I i 0) = t 0 * t 1 + t 0 * t 2 + t 1 * t 2 := by
    simp [ellipticLevelCoefficient, t]
  have hb : f (ellipticLevelCoefficient I i 1) = -(t 0 * t 1 * t 2) := by
    simp [ellipticLevelCoefficient, t]
  obtain ⟨h01, h02, h12⟩ := ellipticLevelTwoTorsion_differences I hI i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rw [ha, hb, ← sub_eq_add_neg]
    change t j ^ 3 + (t 0 * t 1 + t 0 * t 2 + t 1 * t 2) * t j -
      t 0 * t 1 * t 2 = 0
    fin_cases j
    · change (t 0) ^ 3 + (t 0 * t 1 + t 0 * t 2 + t 1 * t 2) * t 0 -
        t 0 * t 1 * t 2 = 0
      linear_combination (t 0) ^ 2 * hs
    · change (t 1) ^ 3 + (t 0 * t 1 + t 0 * t 2 + t 1 * t 2) * t 1 -
        t 0 * t 1 * t 2 = 0
      linear_combination (t 1) ^ 2 * hs
    · change (t 2) ^ 3 + (t 0 * t 1 + t 0 * t 2 + t 1 * t 2) * t 2 -
        t 0 * t 1 * t 2 = 0
      linear_combination (t 2) ^ 2 * hs
  · simpa only [map_sub, map_pow] using (congrArg f h01).symm
  · simpa only [map_sub, map_pow] using (congrArg f h02).symm
  · simpa only [map_sub, map_pow] using (congrArg f h12).symm

/-- The two parameters at any level point are algebraic over a field
containing the short Weierstrass coefficients and the fourth root of unity. -/
theorem ellipticLevelPoint_parameters_isAlgebraic (I : E) (hI : I ^ 2 = -1) (i : κ)
    (f : EllipticLevelBase E κ →ₐ[E] ℂ) {F : Type} [Field F] [Algebra F ℂ]
    (a b : F) (ha : f (ellipticLevelCoefficient I i 0) = algebraMap F ℂ a)
    (hb : f (ellipticLevelCoefficient I i 1) = algebraMap F ℂ b)
    (hIF : IsIntegral F (algebraMap E ℂ I)) (j : Fin 2) :
    IsAlgebraic F (f (affinePolynomialOpenCoord (ellipticLevelOpenPolynomial E κ) (some (i, j)))) := by
  let e := algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
  let s := fun j => f (e (ellipticLevelSqrtPolynomial I i j))
  let t := fun j => f (ellipticLevelTwoTorsion I i j)
  obtain ⟨hroot, h01, h02, h12⟩ := ellipticLevelPoint_torsion I hI i f
  have hr (w : ℂ) (hw : w ∈ ({t 0, t 1, t 2} : Set ℂ)) :
      w ^ 3 + algebraMap F ℂ a * w + algebraMap F ℂ b = 0 := by
    rw [← ha, ← hb]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hroot 0
    · exact hroot 1
    · exact hroot 2
  obtain ⟨h₀, h₁⟩ := ellipticLevelParameters_isAlgebraic a b
    (t 0) (t 1) (t 2) (s 0) (s 1) (s 2) (algebraMap E ℂ I) hIF hr h01 h02 h12
  obtain ⟨hu, ht⟩ := ellipticLevelPoint_parameters I hI i f
  let z := fun j => f (affinePolynomialOpenCoord (ellipticLevelOpenPolynomial E κ) (some (i, j)))
  change IsAlgebraic F (z j)
  change z 0 = s 0 + algebraMap E ℂ I * s 2 at hu
  change z 1 = s 1 / (s 0 + algebraMap E ℂ I * s 2) at ht
  fin_cases j
  · change IsAlgebraic F (z 0)
    rwa [hu]
  · change IsAlgebraic F (z 1)
    rwa [ht]

theorem ellipticLevelPoint_parameters_finite (I : E) (hI : I ^ 2 = -1)
    (i : κ) (a b : ℂ) :
    {z : Fin 2 → ℂ | ∃ f : EllipticLevelBase E κ →ₐ[E] ℂ,
      f (ellipticLevelCoefficient I i 0) = a ∧ f (ellipticLevelCoefficient I i 1) = b ∧
      z = fun j =>
        f (affinePolynomialOpenCoord (ellipticLevelOpenPolynomial E κ) (some (i, j)))}.Finite := by
  let P : Polynomial ℂ := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b
  have hn : P ≠ 0 := by
    intro he
    have hk := congrArg (fun Q : Polynomial ℂ => Q.coeff 3) he
    simpa [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] using hk
  let S := {s : ℂ | ∃ u v : ℂ, P.IsRoot u ∧ P.IsRoot v ∧ s ^ 2 = u - v}
  have hS : S.Finite := ellipticLevelSqrtValues_finite P hn
  let read (s : Fin 3 → ℂ) : Fin 2 → ℂ :=
    ![s 0 + algebraMap E ℂ I * s 2, s 1 / (s 0 + algebraMap E ℂ I * s 2)]
  refine ((Set.Finite.pi' (fun _ : Fin 3 => hS)).image read).subset ?_
  rintro z ⟨f, ha, hb, rfl⟩
  let e := algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
  let s := fun j => f (e (ellipticLevelSqrtPolynomial I i j))
  let t := fun j => f (ellipticLevelTwoTorsion I i j)
  obtain ⟨hroot, h₀, h₁, h₂⟩ := ellipticLevelPoint_torsion I hI i f
  have hrt (j : Fin 3) : P.IsRoot (t j) := by
    simpa [P, Polynomial.IsRoot, ← ha, ← hb, t] using hroot j
  refine ⟨s, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨t 0, t 1, hrt 0, hrt 1, h₀⟩
    · exact ⟨t 0, t 2, hrt 0, hrt 2, h₁⟩
    · exact ⟨t 1, t 2, hrt 1, hrt 2, h₂⟩
  · obtain ⟨hu, ht⟩ := ellipticLevelPoint_parameters I hI i f
    funext j
    fin_cases j
    · exact hu.symm
    · exact ht.symm

/-- A specified tuple of short Weierstrass cubics admits finitely many
complex points on the explicit affine level chart. -/
theorem ellipticLevelPoints_finite (I : E) (hI : I ^ 2 = -1) (a b : κ → ℂ) :
    {f : EllipticLevelBase E κ →ₐ[E] ℂ |
      ∀ i, f (ellipticLevelCoefficient I i 0) = a i ∧
        f (ellipticLevelCoefficient I i 1) = b i}.Finite := by
  let d := ellipticLevelOpenPolynomial E κ
  let read (f : EllipticLevelBase E κ →ₐ[E] ℂ) (i : κ) (j : Fin 2) :=
    f (affinePolynomialOpenCoord d (some (i, j)))
  let T (i : κ) := {z : Fin 2 → ℂ | ∃ f : EllipticLevelBase E κ →ₐ[E] ℂ,
      f (ellipticLevelCoefficient I i 0) = a i ∧ f (ellipticLevelCoefficient I i 1) = b i ∧
      z = read f i}
  have hf (i : κ) : (T i).Finite := ellipticLevelPoint_parameters_finite I hI i (a i) (b i)
  refine Set.Finite.of_injOn (t := {x | ∀ i, x i ∈ T i}) (f := read) ?_ ?_
    (Set.Finite.pi' hf)
  · intro f hf i
    exact ⟨f, (hf i).1, (hf i).2, rfl⟩
  · intro f _ g _ hfg
    apply IsLocalization.algHom_ext (Submonoid.powers d)
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    exact congrFun (congrFun hfg i) j

end Bertrand325
