module

public import Bertrand325.WeierstrassConnectedFrame
public import Bertrand325.WeierstrassGlobalTorsionLabels
public import Bertrand325.WeierstrassLevelFourBasisShift
public import Bertrand325.WeierstrassLevelSectionsUniformized

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Matrix MatrixGroups Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped AlgebraicGeometry

variable {E κ : Type} [Field E] [CharZero E] [Fintype κ]

/-- The actual ordered root halves force the period shift to be congruent
to the identity. This construction uses the geometric periods and the
connected marking space independently of their arithmetic realizations. -/
theorem ellipticLevelFour_periodShift {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (I : E) (hI : I ^ 2 = -1) (i : κ)
    (b : C(T, (Sp (EllipticLevelBase E κ)).pt ℂ)) (x y : C(T, ℂ))
    (hInt : ∀ t, ∃ (τ : ℍ) (w : ℂ), (ellipticLevelCubic I hI i).Pattern (b t) τ w ∧
      ∃ G : GL (Fin 2) ℤ,
        G.val.map (algebraMap ℤ ℂ) *ᵥ ![w * (τ : ℂ),w] = ![x t,y t])
    (t₀ : T) (h₀ : 0 < (x t₀ / y t₀).im)
    (s t : T) (hbase : b s = b t) (M : GL (Fin 2) ℚ)
    (hM : M.val.map (algebraMap ℚ ℂ) *ᵥ ![x s,y s] = ![x t,y t]) :
    ∃ G : GL (Fin 2) ℤ,
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) G = M ∧
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 4)) G = 1 := by
  let C := ellipticLevelCubic I hI i
  haveI : T2Space (C.space.X.pt ℂ) := cubic_t2Space C
  obtain ⟨τ,hx,hτ⟩ := exists_cubicPattern_of_continuousColumn C b x y hInt t₀ h₀
  let S (j : Fin 2) : C(T, C.space.X.pt ℂ) :=
    ⟨fun u => (ellipticLevelFourSection I hI i j).hom.pt (b u),
      (ellipticLevelFourSection I hI i j).hom.continuous_pt.comp b.continuous⟩
  have hs (j : Fin 2) (u : T) : C.space.π.pt (S j u) = b u :=
    (ellipticLevelFourSection I hI i j).pt_over (b u)
  obtain ⟨L,hL,hLabels⟩ := cubicLevelFourLabels_global C b τ y hτ S hs
    (fun u => ellipticLevelFourSections_uniformized I hI i (b u) (hτ u)) t₀
  have htt : C.Pattern (b s) (τ t) (y t) := hbase.symm ▸ hτ t
  have hSections (j : Fin 2) :
      C.e (b s) (y s * ((L j 0 : ℂ) * (τ s : ℂ) + (L j 1 : ℂ)) / 4) =
      C.e (b s) (y t * ((L j 0 : ℂ) * (τ t : ℂ) + (L j 1 : ℂ)) / 4) := by
    have hsame : S j s = S j t :=
      congrArg (ellipticLevelFourSection I hI i j).hom.pt hbase
    have he := (hLabels s j).symm.trans (hsame.trans (hLabels t j))
    rw [← hbase] at he
    exact he
  rw [hx s, hx t] at hM
  exact levelFourShift_of_fixedLevelBasis C (b s) (hτ s) htt L hL hSections M hM

end Bertrand325
