module

public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public noncomputable section

namespace Bertrand325

open scoped KaehlerDifferential

variable {K S T : Type} [CommRing K] [CommRing S] [CommRing T]
  [Algebra K S] [Algebra K T] (e : S →ₐ[K] T)

/-- The relative universal differential map associated with an algebra map. -/
def kaehlerOfAlgHom : Ω[S⁄K] →ₛₗ[e.toRingHom] Ω[T⁄K] := by
  letI : Algebra S T := e.toRingHom.toAlgebra
  letI : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq' (RingHom.ext e.commutes).symm
  let L := KaehlerDifferential.map K K S T
  exact {
    toFun := L
    map_add' := L.map_add
    map_smul' := fun x y => by
      rw [L.map_smul]
      rfl
  }

@[simp] theorem kaehlerOfAlgHom_D (x : S) :
    kaehlerOfAlgHom e (KaehlerDifferential.D K S x) =
      KaehlerDifferential.D K T (e x) := by
  letI : Algebra S T := e.toRingHom.toAlgebra
  letI : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq' (RingHom.ext e.commutes).symm
  exact KaehlerDifferential.map_D K K S T x

end Bertrand325
