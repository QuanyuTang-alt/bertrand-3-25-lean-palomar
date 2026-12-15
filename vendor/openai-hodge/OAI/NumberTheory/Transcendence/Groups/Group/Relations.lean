/- Compatibility modifications by Doubao for Lean 4.36.0-rc2;
   mathematical declarations preserved from OpenAI math commit
   0a7d702ba75db81ba09de7600adeefcd637588c1. Licensed under Apache 2.0. -/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Algebra.Rat

/-!
# Polynomial relations on matrices

We use entries of a matrix and of its inverse in polynomial equations. This file
introduces the convention `glEntries`, evaluation, and `GLRelations`. We include
an application to equations for schematic closures of subvarieties of GL.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial

variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coordinates on GL. False for matrix entries and true for inverse entries. -/
def glEntries (g : GL n R) : Bool × n × n → R
  | (false, i, j) => g.val i j
  | (true, i, j) => (g⁻¹).val i j

@[simp] lemma glEntries_false (g : GL n R) (i j : n) : glEntries g (false,i,j) = g.val i j := rfl
@[simp] lemma glEntries_true (g : GL n R) (i j : n) :
    glEntries g (true,i,j) = (g⁻¹).val i j := rfl

lemma glEntries_map (φ : R →+* S) (g : GL n R) :
    glEntries (GeneralLinearGroup.map φ g) = φ ∘ glEntries g := by
  funext ⟨b, i, j⟩
  cases b <;> rfl

lemma aeval_glEntries_map {K : Type*} [CommRing K] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (g : GL n R) (p : MvPolynomial (Bool × n × n) K) :
    aeval (glEntries (GeneralLinearGroup.map φ.toRingHom g)) p = φ (aeval (glEntries g) p) := by
  rw [glEntries_map, comp_aeval_apply]
  rfl

lemma aeval_glEntries_map_int (φ : R →+* S) (g : GL n R)
    (p : MvPolynomial (Bool × n × n) ℤ) :
    aeval (glEntries (GeneralLinearGroup.map φ g)) p = φ (aeval (glEntries g) p) :=
  aeval_glEntries_map φ.toIntAlgHom g p

/-- Ideal of polynomial relations cutting out a set's affine closure over `K`. -/
def GLRelations (K : Type*) [CommRing K] [Algebra K ℂ] (s : Set (GL n ℂ)) :
    Ideal (MvPolynomial (Bool × n × n) K) where
  carrier := {p | ∀ g ∈ s, aeval (glEntries g) p = 0}
  add_mem' ha hb g hg := by rw [_root_.map_add, ha g hg, hb g hg, add_zero]
  zero_mem' g _ := _root_.map_zero _
  smul_mem' p _ h g hg := by rw [smul_eq_mul, _root_.map_mul, h g hg, mul_zero]

lemma mem_GLRelations {K : Type*} [CommRing K] [Algebra K ℂ] {s : Set (GL n ℂ)}
    {p : MvPolynomial (Bool × n × n) K} :
    p ∈ GLRelations K s ↔ ∀ g ∈ s, aeval (glEntries g) p = 0 := .rfl

lemma comap_GLRelations (K L : Type*) [CommRing K] [CommRing L]
    [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (s : Set (GL n ℂ)) :
    (GLRelations L s).comap (MvPolynomial.map (algebraMap K L)) = GLRelations K s := by
  ext p
  simp only [Ideal.mem_comap, mem_GLRelations, aeval_def, eval₂_map,
    IsScalarTower.algebraMap_eq K L ℂ]

/-!
Let `s` give the complex points of a reduced closed subscheme in GL over ℚ,
with defining ideal thus `GLRelations ℚ s`. Then its schematic closure in GL
over ℤ has defining ideal `GLRelations ℤ s` — the contraction by
`comap_GLRelations`.
-/

/-- Predicate on a matrix: point of the integral model. -/
def IsModelPoint (s : Set (GL n ℂ)) (x : GL n R) : Prop :=
  ∀ p ∈ GLRelations ℤ s, aeval (glEntries x) p = 0

lemma isModelPoint_of_mem {s : Set (GL n ℂ)} {x : GL n ℂ} (hx : x ∈ s) :
    IsModelPoint s x :=
  fun _ hp => mem_GLRelations.mp hp x hx

lemma IsModelPoint.map {s : Set (GL n ℂ)} {x : GL n R} (hx : IsModelPoint s x) (f : R →+* S) :
    IsModelPoint s (GeneralLinearGroup.map f x) := by
  intro p hp
  rw [aeval_glEntries_map_int, hx p hp, _root_.map_zero]

lemma IsModelPoint.of_map {s : Set (GL n ℂ)} {x : GL n R} (f : R →+* S) (hf : Function.Injective f)
    (hx : IsModelPoint s (GeneralLinearGroup.map f x)) : IsModelPoint s x := by
  intro p hp
  apply hf
  rw [← aeval_glEntries_map_int, hx p hp, _root_.map_zero]

section

variable (n R)

/-- Matrices of indeterminates for GL (false) and its inverse (true). -/
def glVars (b : Bool) : Matrix n n (MvPolynomial (Bool × n × n) R) :=
  of fun i j => X (b,i,j)

variable {n} [Algebra R ℂ]

/-- The standard defining equations of GL are among the relations. -/
lemma glVars_mul_mem_GLRelations (s : Set (GL n ℂ)) (b : Bool) (i j : n) :
    (glVars n R b * glVars n R (!b) - 1) i j ∈ GLRelations R s := by
  intro g _
  cases b
  · have h : ∑ k, g.val i k*(g⁻¹).val k j = (1 : Matrix n n ℂ) i j := by
      rw [← Matrix.mul_apply]
      exact congrArg (fun x : Matrix n n ℂ ↦ x i j) g.mul_inv
    have hp : ((glVars n R false*glVars n R !false)-1) i j =
        (glVars n R false*glVars n R true) i j-(1 : Matrix n n (MvPolynomial (Bool × n × n) R)) i j := rfl
    rw [hp]
    rw [show (glVars n R false*glVars n R true) i j = ∑ k, glVars n R false i k*glVars n R true k j from Matrix.mul_apply ..]
    have hu : (aeval (glEntries g)) ((1 : Matrix n n (MvPolynomial (Bool × n × n) R)) i j) =
        (1 : Matrix n n ℂ) i j := by
      have h1 := Matrix.one_apply (α := MvPolynomial (Bool × n × n) R) (i := i) (j := j)
      have h2 := Matrix.one_apply (α := ℂ) (i := i) (j := j)
      rw [h1,h2]
      by_cases hij : i=j <;> simp [hij]
    simpa [glVars, one_apply, sub_eq_zero,hu] using h
  · have h : ∑ k, (g⁻¹).val i k*g.val k j = (1 : Matrix n n ℂ) i j := by
      rw [← Matrix.mul_apply]
      exact congrArg (fun x : Matrix n n ℂ ↦ x i j) g.inv_mul
    have hp : ((glVars n R true*glVars n R !true)-1) i j =
        (glVars n R true*glVars n R false) i j-(1 : Matrix n n (MvPolynomial (Bool × n × n) R)) i j := rfl
    rw [hp]
    rw [show (glVars n R true*glVars n R false) i j = ∑ k, glVars n R true i k*glVars n R false k j from Matrix.mul_apply ..]
    have hu : (aeval (glEntries g)) ((1 : Matrix n n (MvPolynomial (Bool × n × n) R)) i j) =
        (1 : Matrix n n ℂ) i j := by
      have h1 := Matrix.one_apply (α := MvPolynomial (Bool × n × n) R) (i := i) (j := j)
      have h2 := Matrix.one_apply (α := ℂ) (i := i) (j := j)
      rw [h1,h2]
      by_cases hij : i=j <;> simp [hij]
    simpa [glVars, one_apply, sub_eq_zero,hu] using h

end

lemma isRadical_GLRelations [Algebra R ℂ] (s : Set (GL n ℂ)) :
    (GLRelations R s).IsRadical := by
  rintro p ⟨k, h⟩ g hg
  specialize h g hg
  rw [_root_.map_pow] at h
  by_contra h'
  exact pow_ne_zero _ h' h

end OAI.NumberTheory.Transcendence.Groups
