module
public import Definitions.Def_ModularForm_HeckeOperator
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import P2M.Util
public import P2M.Sol.S_ModularForm_exists_degeneracy_Gamma0

@[expose] public section


theorem ModularForm.exists_degeneracy_Gamma0 {k : ℤ} {M N d : ℕ} [NeZero N] (hd : d * M ∣ N) (f : ModularForm (CongruenceSubgroup.Gamma0 M) k) : ∃ g : ModularForm (CongruenceSubgroup.Gamma0 N) k, ⇑g = fun τ ↦ f (ModularForm.heckeDiagMatrix d • τ) := by p2m_exact_reverting @_root_.P2MW.S_ModularForm_exists_degeneracy_Gamma0.solution
