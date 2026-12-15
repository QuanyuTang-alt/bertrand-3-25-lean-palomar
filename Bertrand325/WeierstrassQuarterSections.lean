module

public import Bertrand325.WeierstrassCubicModel
public import Bertrand325.EllipticLevelFamily
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry

section Ring

variable {R : Type} [CommRing R]

def quarterCubicX (u r s : R) : R := u + r * s

def quarterCubicHalfY (r s : R) : R := r * s * (r + s)

theorem quarterCubic_equation {u v w r s : R} (hsum : u + v + w = 0)
    (hr : r ^ 2 = u - v) (hs : s ^ 2 = u - w) :
    let x := quarterCubicX u r s
    quarterCubicHalfY r s ^ 2 = x ^ 3 + (u * v + u * w + v * w) * x - u * v * w := by
  let x := quarterCubicX u r s
  have h₁ : x - u = r * s := by dsimp [x, quarterCubicX]; ring
  have h₂ : x - v = r * (r + s) := by
    dsimp [x, quarterCubicX]
    linear_combination -hr
  have h₃ : x - w = s * (r + s) := by
    dsimp [x, quarterCubicX]
    linear_combination -hs
  change quarterCubicHalfY r s ^ 2 = _
  calc
    quarterCubicHalfY r s ^ 2 = (x-u) * (x-v) * (x-w) := by
      rw [h₁,h₂,h₃]
      unfold quarterCubicHalfY
      ring
    _ = x ^ 3 + (u*v+u*w+v*w)*x - u*v*w := by
      linear_combination -x ^ 2 * hsum

/-- A section of the genuine upstream projective cubic with globally regular
affine coordinates. -/
structure AffineCubicSection (C : MixedTate.Elliptic.Cubic (Sp R)) (x y : R) where
  hom : Sp R ⟶ C.space.X
  isSection : hom ≫ C.space.π = 𝟙 (Sp R)
  coords : PSpace.HasCoords (hom ≫ C.emb) ![Sp.raw x, Sp.raw y, 1]

namespace AffineCubicSection

variable {C : MixedTate.Elliptic.Cubic (Sp R)} {x y : R} (s : AffineCubicSection C x y)

theorem pt_over (b : (Sp R).pt ℂ) : C.space.π.pt (s.hom.pt b) = b := by
  rw [← Scheme.pt.pt_comp, s.isSection, Scheme.pt.pt_id]

theorem pt_coords (b : (Sp R).pt ℂ) :
    PSpace.Rep (C.emb.pt (s.hom.pt b)) ![b.toRingHom x, b.toRingHom y, 1] := by
  rw [← Scheme.pt.pt_comp]
  convert s.coords.rep b using 1
  funext i
  fin_cases i <;> simp

theorem pt_aff (b : (Sp R).pt ℂ) :
    (s.hom.pt b).support ∈ C.aff ∧ (s.hom.pt b).eval C.x = b.toRingHom x ∧
      (s.hom.pt b).eval C.y = b.toRingHom y :=
  C.aff_local_iff.mp (s.pt_coords b)

end AffineCubicSection

/-- Algebraic regularity of the explicit Weierstrass section in the cubic
coordinates with doubled ordinate. -/
def weierstrassAffineSection {a b x y : R} (h6 : IsUnit (6 : R))
    (hD : IsUnit (4*a^3+27*b^2)) (he : y ^ 2 = x ^ 3 + a*x + b) :
    AffineCubicSection (weierstrassCubicModel a b h6 hD) x (2*y) := by
  let C := weierstrassCubicModel a b h6 hD
  have hcurve : (2 * y) ^ 2 = 4 * x ^ 3 - (-4 * a) * x - (-4 * b) := by
    linear_combination 4 * he
  have hr : (Sp.raw (2*y)) ^ 2 =
      4*(Sp.raw x)^3 - (𝟙 (Sp R) : Sp R ⟶ Sp R).rawMap C.p * Sp.raw x -
        (𝟙 (Sp R) : Sp R ⟶ Sp R).rawMap C.q := by
    rw [Scheme.Hom.id_rawMap, RingHom.id_apply, RingHom.id_apply]
    simpa only [C, weierstrassCubicModel, map_pow, map_sub, map_mul, map_ofNat]
      using congrArg (Sp.raw (R := R)) hcurve
  let h := C.exists_hom_aff (𝟙 (Sp R)) (Sp.raw x) (Sp.raw (2*y))
    (fun z _ => Sp.regAt_raw ..) (fun z _ => Sp.regAt_raw ..) hr
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2⟩

end Ring

section Level

variable {E κ : Type} [Field E] [CharZero E] [Fintype κ]

abbrev ellipticLevelSquareRoot (I : E) (i : κ) (j : Fin 3) : EllipticLevelBase E κ :=
  algebraMap (MvPolynomial (κ × Fin 2) E) (EllipticLevelBase E κ)
    (ellipticLevelSqrtPolynomial I i j)

theorem ellipticLevelBase_six_isUnit : IsUnit (6 : EllipticLevelBase E κ) := by
  have h : IsUnit (6 : E) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_ofNat] using h.map (algebraMap E (EllipticLevelBase E κ))

def ellipticLevelCubic (I : E) (hI : I^2 = -1) (i : κ) :
    MixedTate.Elliptic.Cubic (Sp (EllipticLevelBase E κ)) :=
  weierstrassCubicModel (ellipticLevelCoefficient I i 0) (ellipticLevelCoefficient I i 1)
    ellipticLevelBase_six_isUnit (ellipticLevelCoefficient_discriminant_isUnit I hI i)

def ellipticLevelFourX (I : E) (i : κ) : Fin 2 → EllipticLevelBase E κ :=
  let u := ellipticLevelTwoTorsion I i
  let r := ellipticLevelSquareRoot I i
  ![quarterCubicX (u 0) (r 0) (r 1),
    quarterCubicX (u 1) (algebraMap E _ I * r 0) (r 2)]

def ellipticLevelFourHalfY (I : E) (i : κ) : Fin 2 → EllipticLevelBase E κ :=
  let r := ellipticLevelSquareRoot I i
  ![quarterCubicHalfY (r 0) (r 1),
    quarterCubicHalfY (algebraMap E _ I * r 0) (r 2)]

theorem ellipticLevelSquareRoot_flipped (I : E) (hI : I ^ 2 = -1) (i : κ) :
    (algebraMap E _ I * ellipticLevelSquareRoot I i 0) ^ 2 =
      ellipticLevelTwoTorsion I i 1 - ellipticLevelTwoTorsion I i 0 := by
  rw [mul_pow, ← map_pow, hI, map_neg, map_one,
    ← (ellipticLevelTwoTorsion_differences I hI i).1]
  ring

theorem ellipticLevelFour_equation (I : E) (hI : I ^ 2 = -1) (i : κ) (j : Fin 2) :
    (ellipticLevelFourHalfY I i j) ^ 2 =
      (ellipticLevelFourX I i j) ^ 3 +
      (ellipticLevelCoefficient I i 0) * ellipticLevelFourX I i j +
      ellipticLevelCoefficient I i 1 := by
  let u := ellipticLevelTwoTorsion I i
  let r := ellipticLevelSquareRoot I i
  obtain ⟨h₀,h₁,h₂⟩ := ellipticLevelTwoTorsion_differences I hI i
  have hsum := ellipticLevelTwoTorsion_sum I i
  fin_cases j
  · have h := quarterCubic_equation hsum h₀.symm h₁.symm
    change quarterCubicHalfY (r 0) (r 1) ^ 2 =
      quarterCubicX (u 0) (r 0) (r 1) ^ 3 +
        (u 0*u 1+u 0*u 2+u 1*u 2) * quarterCubicX (u 0) (r 0) (r 1) +
          (-(u 0*u 1*u 2))
    simpa only [sub_eq_add_neg] using h
  · have hswap : u 1 + u 0 + u 2 = 0 := by linear_combination hsum
    have h := quarterCubic_equation hswap (ellipticLevelSquareRoot_flipped I hI i) h₂.symm
    change quarterCubicHalfY (algebraMap E _ I * r 0) (r 2) ^ 2 =
      quarterCubicX (u 1) (algebraMap E _ I * r 0) (r 2) ^ 3 +
        (u 0*u 1+u 0*u 2+u 1*u 2) *
          quarterCubicX (u 1) (algebraMap E _ I * r 0) (r 2) + (-(u 0*u 1*u 2))
    let x := quarterCubicX (u 1) (algebraMap E _ I * r 0) (r 2)
    change quarterCubicHalfY (algebraMap E _ I * r 0) (r 2) ^ 2 =
      x ^ 3 + (u 1*u 0+u 1*u 2+u 0*u 2)*x-u 1*u 0*u 2 at h
    change quarterCubicHalfY (algebraMap E _ I * r 0) (r 2) ^ 2 = _
    linear_combination h

/-- The two ordered roots give two genuine scheme sections over the explicit
principal-open level base. Their affine coordinates are the root halves. -/
def ellipticLevelFourSection (I : E) (hI : I ^ 2 = -1) (i : κ) (j : Fin 2) :
    AffineCubicSection (ellipticLevelCubic I hI i) (ellipticLevelFourX I i j)
      (2 * ellipticLevelFourHalfY I i j) :=
  weierstrassAffineSection ellipticLevelBase_six_isUnit
    (ellipticLevelCoefficient_discriminant_isUnit I hI i) (ellipticLevelFour_equation I hI i j)

end Level

end Bertrand325
