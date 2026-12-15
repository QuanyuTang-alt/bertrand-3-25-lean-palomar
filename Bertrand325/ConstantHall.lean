module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public noncomputable section

open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

/-- The Hall whose parameter scheme is the spectrum of its number field. -/
def Hall.onField (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] : Hall where
  E := E
  A := E
  smooth := {}
  geometric F := (Algebra.TensorProduct.lid E F).injective.isDomain _
  a := ⟨algebraMap E ℂ, fun _ => rfl⟩

/-- Its complex point is determined by the given embedding of the number field. -/
instance Hall.onField_subsingleton_pt (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    Subsingleton (Hall.onField E).Pt :=
  ⟨fun x y => Sol.ext fun a => (x.commutes a).trans (y.commutes a).symm⟩

/-- The coefficient morphism with the constant lift of the marking. -/
def Hall.constantPass (H : Hall) : Pass H (Hall.onField H.E) where
  toHom :=
    { ψ := algebraMap H.E H.A
      le := le_rfl
      comm _ := rfl }
  lift := ContinuousMap.const H.Mark (Hall.onField H.E).zero
  loc_lift _ := Subsingleton.elim _ _

@[simp]
theorem Hall.constantPass_ψ (H : Hall) : H.constantPass.ψ = algebraMap H.E H.A := rfl

@[simp]
theorem Hall.constantPass_lift (H : Hall) (s : H.Mark) :
    H.constantPass.lift s = (Hall.onField H.E).zero := rfl

theorem Hall.constantPass_pointed (H : Hall) : H.constantPass.Pointed := rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
