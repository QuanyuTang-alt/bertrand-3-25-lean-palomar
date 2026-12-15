module
public import Mathlib
public import Definitions.Def_ModularCurve_X0
public import Definitions.Def_ModularCurve_JqCoeff
public import Definitions.Def_ModularCurve_PrimCosetReps
public import P2M.Util
public import P2M.Sol.S_ModularCurve_card_primCosetReps_eq_dedekindPsi

@[expose] public section


theorem ModularCurve.card_primCosetReps_eq_dedekindPsi (N : ℕ) (hN : N ≠ 0) :
    (ModularCurve.primCosetReps N).card = ModularCurve.dedekindPsi N := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_card_primCosetReps_eq_dedekindPsi.solution
