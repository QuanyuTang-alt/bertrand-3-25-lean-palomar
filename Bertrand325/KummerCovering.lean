module
public import Bertrand325.KummerIntegrals
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Tactic

@[expose] public noncomputable section
open unitInterval
open scoped Topology
namespace Bertrand325

/-- The complex points of the multiplicative group. -/
abbrev PuncturedComplex := {z : ℂ // z ≠ 0}

/-- The exponential covering on the genuine punctured complex line. -/
def puncturedExp (z : ℂ) : PuncturedComplex := ⟨Complex.exp z, Complex.exp_ne_zero z⟩

/-- The straight lift of the Kummer path in the universal cover. -/
def kummerLift (z : ℂ) : Path (0 : ℂ) z where
  toFun t := (t.val : ℂ) * z
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

def puncturedKummerPath (z : ℂ) : Path (puncturedExp 0) (puncturedExp z) :=
  (kummerLift z).map Complex.isCoveringMap_exp.continuous

@[simp] theorem puncturedKummerPath_val (z : ℂ) (t : I) :
    (puncturedKummerPath z t).val = kummerPath z t := rfl

/-- Tate's positive loop, based at 1 on the punctured line. -/
def positiveTateLoop : Path (puncturedExp 0) (puncturedExp 0) :=
  (puncturedKummerPath theta).cast rfl
    (Subtype.ext (Complex.exp_zero.trans Complex.exp_two_pi_mul_I.symm))

/-- The fundamental group of the punctured line is identified with the deck
translations of the exponential cover, expressed in the basis `2πi`. -/
def puncturedWindingIso : FundamentalGroup PuncturedComplex (puncturedExp 0) ≃* Multiplicative ℤ :=
  (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
    (x := puncturedExp 0) ⟨0, rfl⟩).trans
    (MulOpposite.opMulEquiv.symm.trans (AddSubgroup.zmultiplesEquivInt theta_ne_zero).toMultiplicative)

/-- The analytic Tate loop indeed represents positive winding one. -/
theorem positiveTateLoop_winding :
    (puncturedWindingIso (.of (.mk positiveTateLoop))).toAdd = 1 := by
  let g : AddSubgroup.zmultiples theta := ⟨(1 : ℤ) • theta, AddSubgroup.zsmul_mem_zmultiples _ _⟩
  have he : (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
      (x := puncturedExp 0) ⟨0, rfl⟩) (.of (.mk positiveTateLoop)) =
      .op (.ofAdd g) := by
    apply Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_mk_eq
      (Γ := (kummerLift theta).toContinuousMap)
    · rfl
    · simp
    · change (kummerLift theta) 1 = (g : ℂ) + 0
      simp [g]
  unfold puncturedWindingIso
  rw [MulEquiv.trans_apply, he]
  change AddSubgroup.zmultiplesEquivInt theta_ne_zero g = 1
  exact AddSubgroup.zmultiplesEquivInt_apply_zsmul theta_ne_zero 1

/-- Exponentiating a straight lift divided by `n` gives the compatible root
path in the power covering. This keeps track of the branch at the endpoint. -/
def kummerRoot (z : ℂ) (n : ℕ) : ℂ := Complex.exp (z / n)

theorem kummerRoot_pow (z : ℂ) {n : ℕ} (hn : n ≠ 0) : kummerRoot z n ^ n = Complex.exp z := by
  unfold kummerRoot
  rw [← Complex.exp_nat_mul, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

theorem kummerRoot_compatible (z : ℂ) {m n : ℕ} (hm : m ≠ 0) :
    kummerRoot z (m * n) ^ m = kummerRoot z n := by
  unfold kummerRoot
  rw [← Complex.exp_nat_mul, Nat.cast_mul, mul_comm (m : ℂ), mul_comm (m : ℂ) (n : ℂ),
    ← div_div, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]

/-- The chosen endpoints are algebraic whenever the Kummer endpoint is. -/
theorem kummerRoot_isAlgebraic (z : ℂ) {n : ℕ} (hn : n ≠ 0)
    (hz : IsAlgebraic ℚ (Complex.exp z)) : IsAlgebraic ℚ (kummerRoot z n) :=
  IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) (kummerRoot_pow z hn ▸ hz)

/-- The root selected by the positive Tate loop is the primitive cyclotomic root. -/
theorem kummerRoot_theta_primitive {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (kummerRoot theta n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- In the actual power covering, the path determined by `z` lifts to the
path with exponent divided by `n`, starting at the unit, with the specified endpoint. -/
theorem kummer_power_monodromy (z : ℂ) {n : ℕ} (hn : n ≠ 0) :
    let cov := isCoveringMap_npow n (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0)
    (cov.monodromy (.mk (puncturedKummerPath z))
      ⟨puncturedExp 0, Subtype.ext (by simp [puncturedExp])⟩ : PuncturedComplex) =
      puncturedExp (z / n) := by
  dsimp only
  rw [← (puncturedKummerPath (z / n)).target]
  apply (isCoveringMap_npow n (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0)).monodromy_eq_apply_one
    (Γ := (puncturedKummerPath (z / n)).toContinuousMap)
  · funext t
    apply Subtype.ext
    change Complex.exp ((t.val : ℂ) * (z / n)) ^ n = Complex.exp ((t.val : ℂ) * z)
    rw [← mul_div_assoc, ← kummerRoot]
    exact kummerRoot_pow _ hn
  · exact (puncturedKummerPath (z / n)).source

end Bertrand325
