module

public import Bertrand325.WeierstrassShortSplitLevel
public import Bertrand325.WeierstrassQuarterSections
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Matrix UpperHalfPlane
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Modularity.EC
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry

variable {E κ : Type} [Field E] [CharZero E] [Fintype κ]

/-- Under every analytic period frame of an elliptic factor, the two
global algebraic sections give a basis of the four-torsion lattice. -/
theorem ellipticLevelFourSections_uniformized (I : E) (hI : I ^ 2 = -1) (i : κ)
    (b : (Sp (EllipticLevelBase E κ)).pt ℂ) {τ : ℍ} {w : ℂ}
    (h : (ellipticLevelCubic I hI i).Pattern b τ w) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℤ, IsUnit (L.map (Int.castRingHom (ZMod 4))) ∧
      ∀ j, (ellipticLevelFourSection I hI i j).hom.pt b =
        (ellipticLevelCubic I hI i).e b (w * ((L j 0 : ℂ) * (τ : ℂ) + (L j 1 : ℂ)) / 4) := by
  let C := ellipticLevelCubic I hI i
  let f := b.toRingHom
  let t := ellipticLevelTwoTorsion I i
  let r := ellipticLevelSquareRoot I i
  let a := ellipticLevelCoefficient I i 0
  let d := ellipticLevelCoefficient I i 1
  let J : EllipticLevelBase E κ := algebraMap E _ I
  let u (j : Fin 3) := w^2 * f (t j)
  let s (j : Fin 3) := w * f (r j)
  let v := w * f (J * r 0)
  have hsum : u 0 + u 1 + u 2 = 0 := by
    have hh := congrArg f (ellipticLevelTwoTorsion_sum I i)
    simp only [map_add,map_zero] at hh
    dsimp only [u,t]
    linear_combination w ^ 2 * hh
  obtain ⟨hd₀,hd₁,hd₂⟩ := ellipticLevelTwoTorsion_differences I hI i
  have H {q : EllipticLevelBase E κ} {j k : Fin 3} (e : q^2 = t j-t k) :
      (w * f q)^2 = u j-u k := by
    have eh := congrArg f e
    simp only [map_pow,map_sub] at eh
    dsimp only [u]
    linear_combination w ^ 2 * eh
  have h₀₁ : s 0 ^ 2 = u 0-u 1 := H hd₀.symm
  have h₀₂ : s 1 ^ 2 = u 0-u 2 := H hd₁.symm
  have h₁₂ : s 2 ^ 2 = u 1-u 2 := H hd₂.symm
  have h₁₀ : v ^ 2 = u 1-u 0 := H (ellipticLevelSquareRoot_flipped I hI i)
  have hs (j : Fin 3) : s j ≠ 0 :=
    mul_ne_zero h.ne (((ellipticLevelSqrt_isUnit I hI i j).map f).ne_zero)
  have huv : u 0 ≠ u 1 := fun he => (pow_ne_zero _ (hs 0)) (h₀₁.trans (sub_eq_zero.mpr he))
  have huw : u 0 ≠ u 2 := fun he => (pow_ne_zero _ (hs 1)) (h₀₂.trans (sub_eq_zero.mpr he))
  have hvw : u 1 ≠ u 2 := fun he => (pow_ne_zero _ (hs 2)) (h₁₂.trans (sub_eq_zero.mpr he))
  have hpow₄ : w ^ 4 ≠ 0 := pow_ne_zero _ h.ne
  have hpow₆ : w ^ 6 ≠ 0 := pow_ne_zero _ h.ne
  have hcp : b.eval C.p = f (-4*a) := Sp.eval_raw _ _
  have hcq : b.eval C.q = f (-4*d) := Sp.eval_raw _ _
  have hA0 : (Short τ).a₄ = w^4 * f a := by
    have e : (b.eval C.p) * w^4 = (stdPair τ).g₂ :=
      (eq_div_iff hpow₄).mp ((C.pair₂ b).symm.trans h.g₂)
    change -(stdPair τ).g₂ / 4 = _
    rw [← e, hcp]
    simp only [map_mul, map_neg, map_ofNat]
    ring
  have hB0 : (Short τ).a₆ = w^6 * f d := by
    have e : (b.eval C.q) * w^6 = (stdPair τ).g₃ :=
      (eq_div_iff hpow₆).mp ((C.pair₃ b).symm.trans h.g₃)
    change -(stdPair τ).g₃ / 4 = _
    rw [← e, hcq]
    simp only [map_mul, map_neg, map_ofNat]
    ring
  have hA : (Short τ).a₄ = u 0*u 1+u 0*u 2+u 1*u 2 := by
    rw [hA0]
    change w^4 * f (t 0*t 1+t 0*t 2+t 1*t 2) = _
    simp only [u,map_add,map_mul]
    ring
  have hB : (Short τ).a₆ = -(u 0*u 1*u 2) := by
    rw [hB0]
    change w^6 * f (-(t 0*t 1*t 2)) = _
    simp only [u,map_neg,map_mul]
    ring
  obtain ⟨L,hL,hZ⟩ := shortUniformization_splitLevelFour τ hsum hA hB huv huw hvw
    h₀₁ h₀₂ h₁₀ h₁₂
  refine ⟨L,hL,fun j => ?_⟩
  let X := ellipticLevelFourX I i j
  let Y := ellipticLevelFourHalfY I i j
  let p := (ellipticLevelFourSection I hI i j).hom.pt b
  let z := ((τ : ℂ) * L j 0 + L j 1) / 4
  have h₁ (j : Fin 2) : (![u 0 + s 0*s 1,u 1 + v*s 2] : Fin 2 → ℂ) j =
      w^2 * f (ellipticLevelFourX I i j) := by
    fin_cases j
    · change u 0+s 0*s 1 = w^2 * f (t 0+r 0*r 1)
      simp only [u,s,map_add,map_mul]
      ring
    · change u 1+v*s 2 = w^2 * f (t 1+(J*r 0)*r 2)
      simp only [u,s,v,map_add,map_mul]
      ring
  have h₂ (j : Fin 2) :
      (![s 0*s 1*(s 0+s 1), v*s 2*(v+s 2)] : Fin 2 → ℂ) j =
        w^3 * f (ellipticLevelFourHalfY I i j) := by
    fin_cases j
    · change s 0*s 1*(s 0+s 1) = w^3 * f (r 0*r 1*(r 0+r 1))
      simp only [s,map_add,map_mul]
      ring
    · change v*s 2*(v+s 2) = w^3 * f ((J*r 0)*r 2*(J*r 0+r 2))
      simp only [s,v,map_add,map_mul]
      ring
  obtain ⟨he,hz⟩ := hZ j
  rw [h₁ j, h₂ j] at he
  have hz' : unif τ z = (Short τ).aff (w^2*f X) (w^3*f Y) he := by
    simpa only [h₁ j,h₂ j] using hz
  obtain ⟨ha,hx,hy⟩ := (ellipticLevelFourSection I hI i j).pt_aff b
  have hy' : p.eval C.y = 2 * f Y := hy.trans (by
    change f (2*Y) = _
    rw [map_mul,map_ofNat])
  have hEq := cubicPoint_eq_scaledUniformization_of_shortPoint C b p h
    ((ellipticLevelFourSection I hI i j).pt_over b) ha hx hy' he hz'
  convert hEq using 2
  dsimp only [z]
  ring

end Bertrand325
