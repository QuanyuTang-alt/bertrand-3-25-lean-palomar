module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
public import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.NumberTheory.Transcendence.Groups.RationalPoint

@[expose] public noncomputable section

namespace Bertrand325

open Matrix OAI.NumberTheory.Transcendence.Groups

/-- A rational change of Betti basis and a relabeling of its indices
preserve the Mumford–Tate dimension. -/
theorem mt_zdim_of_rational_frame_change {n m : Type}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (e : n ≃ m) (g : GL m ℚ) (M : MHS n) (N : MHS m)
    (h : ∀ t, N.action t = MulAut.conj (GeneralLinearGroup.map (algebraMap ℚ ℂ) g)
      (glReindex e (M.action t))) :
    zdim (N.mt : Set (GL m ℂ)) = zdim (M.mt : Set (GL n ℂ)) := by
  let B := GeneralLinearGroup.map (algebraMap ℚ ℂ) g
  let a := (glReindex (R := ℂ) e).trans (MulAut.conj B)
  have hr : Regular a.toMonoidHom := (regular_mulAut_conj B).comp (regular_glReindex e)
  have hB : IsRationalPoint ℚ B := isRationalPoint_gl_iff_range.mpr ⟨g, rfl⟩
  have he : EquivariantOver ℚ a.toMonoidHom := by
    intro σ hσ v
    have hi : twist σ B⁻¹ = B⁻¹ := by
      change GeneralLinearGroup.map σ.toRingHom B⁻¹ = B⁻¹
      rw [map_inv]
      exact congrArg Inv.inv (hB σ hσ)
    change twist σ (B * glReindex e v * B⁻¹) = B * glReindex e (twist σ v) * B⁻¹
    simp only [twist_mul, hi, hB σ hσ, twist_glReindex]
  have hMT : M.mt.map a.toMonoidHom = N.mt := map_zSubgroupClosureOver_range hr he h
  rw [← hMT, Subgroup.coe_map, hr.zdim_image_of_injective a.injective]

/-- Duality preserves the Mumford–Tate dimension through its
inverse-transpose action. -/
theorem mt_zdim_of_dual {n : Type} [Fintype n] [DecidableEq n] (M : MHS n) :
    zdim (M.dual.mt : Set (GL n ℂ)) = zdim (M.mt : Set (GL n ℂ)) := by
  have hm : M.mt.map glDual = M.dual.mt :=
    map_zSubgroupClosureOver_range regular_glDual (equivariant_glDual ℚ) M.dual_action
  have hi : Function.Injective (glDual (n := n) (R := ℂ)) := fun x y h => by
    simpa only [glDual_glDual] using congrArg (glDual (n := n) (R := ℂ)) h
  rw [← hm, Subgroup.coe_map, regular_glDual.zdim_image_of_injective hi]

end Bertrand325
