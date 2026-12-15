module

public import Bertrand325.WeierstrassTorusProduct
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Unif
public import OAI.NumberTheory.Transcendence.Geo.An.Separated

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry CategoryTheory Filter Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Coordinates along the chosen real basis `τ,1` of the standard lattice. -/
def latticeRealCoordinates (τ : ℍ) (x : ℝ × ℝ) : ℂ :=
  (x.1 : ℂ) * (τ : ℂ) + (x.2 : ℂ)

theorem latticeRealCoordinates_surjective (τ : ℍ) :
    Function.Surjective (latticeRealCoordinates τ) := by
  intro z
  let r := z.im / (τ : ℂ).im
  let s := z.re - r * (τ : ℂ).re
  refine ⟨(r, s), Complex.ext ?_ ?_⟩
  · simp [latticeRealCoordinates, s]
  · simp [latticeRealCoordinates, r, div_mul_cancel₀ _ τ.im_pos.ne']

theorem latticeRealCoordinates_sub_mem_iff (τ : ℍ) (x y : ℝ × ℝ) :
    latticeRealCoordinates τ x - latticeRealCoordinates τ y ∈ lat τ ↔
      realTorusQuotient x = realTorusQuotient y := by
  rw [mem_lat, realTorusQuotient_eq_iff]
  have e : latticeRealCoordinates τ x - latticeRealCoordinates τ y =
      ((x.1 - y.1 : ℝ) : ℂ) * (τ : ℂ) + ((x.2 - y.2 : ℝ) : ℂ) := by
    simp only [latticeRealCoordinates, Complex.ofReal_sub]
    ring
  rw [e]
  constructor
  · rintro ⟨a, b, h⟩
    have h' : ((a : ℝ) : ℂ) * (τ : ℂ) + ((b : ℝ) : ℂ) =
        ((x.1 - y.1 : ℝ) : ℂ) * (τ : ℂ) + ((x.2 - y.2 : ℝ) : ℂ) := by
      push_cast at h ⊢
      exact h
    obtain ⟨ha, hb⟩ := indep_real τ h'
    exact ⟨a, b, ha.symm, hb.symm⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨a, b, by rw [ha, hb]; push_cast <;> rfl⟩

private theorem real_half_ne_int (m : ℤ) : (1 / 2 : ℝ) ≠ (m : ℝ) := by
  intro h
  have hm₀ : 0 < (m : ℝ) := by rw [← h]; norm_num
  have hm₁ : (m : ℝ) < 1 := by rw [← h]; norm_num
  have h₀ : 0 < m := by exact_mod_cast hm₀
  have h₁ : m < 1 := by exact_mod_cast hm₁
  omega

/-- A shift by half the transverse period makes each coordinate loop miss
the puncture, for every value of the elliptic periods. -/
theorem shiftedCoordinateLoop_off_lattice (τ : ℍ) (t : ℝ) :
    latticeRealCoordinates τ (t, 1 / 2) ∉ lat τ ∧
      latticeRealCoordinates τ (1 / 2, t) ∉ lat τ := by
  have castCoordinate (x : ℝ × ℝ) (a b : ℤ)
      (h : (a : ℂ) * (τ : ℂ) + (b : ℂ) = latticeRealCoordinates τ x) :
      (a : ℝ) = x.1 ∧ (b : ℝ) = x.2 := by
    apply indep_real τ
    push_cast
    exact h
  constructor
  · intro h
    obtain ⟨a, b, h⟩ := mem_lat.mp h
    exact real_half_ne_int b (castCoordinate _ a b h).2.symm
  · intro h
    obtain ⟨a, b, h⟩ := mem_lat.mp h
    exact real_half_ne_int a (castCoordinate _ a b h).1.symm

variable {S : Scheme.{0}} (C : Cubic S)

/-- The two shifted coordinate loops remain in the affine chart. -/
theorem shiftedCubicLoop_mem_affine (b : S.pt ℂ) (τ : ℍ) (w : ℂ)
    (h : C.Pattern b τ w) (t : ℝ) :
    (C.e b (w * latticeRealCoordinates τ (t, 1 / 2))).support ∈ C.aff ∧
      (C.e b (w * latticeRealCoordinates τ (1 / 2, t))).support ∈ C.aff := by
  have hh := shiftedCoordinateLoop_off_lattice τ t
  exact ⟨C.aff_e.mpr ((h.mem _).not.mpr hh.1), C.aff_e.mpr ((h.mem _).not.mpr hh.2)⟩

/-- The holomorphic local periods restrict to continuous choices on one
open neighborhood. Compact probes can be taken inside this neighborhood. -/
theorem exists_continuous_cubicPattern {A : Type} [TopologicalSpace A] [Plots A]
    {b : A → S.pt ℂ} {a : A} (hb : HolAt b a) :
    ∃ U : Set A, IsOpen U ∧ a ∈ U ∧
      ∃ (τ : C(U, ℍ)) (w : C(U, ℂ)), ∀ t : U, C.Pattern (b t) (τ t) (w t) := by
  obtain ⟨τ, w, hτ, hw, hP⟩ := C.local_pattern hb
  have h : ∀ᶠ t in 𝓝 a, C.Pattern (b t) (τ t) (w t) ∧
      HolAt (fun z => ((τ z : ℍ) : ℂ)) t ∧ HolAt w t := by
    filter_upwards [hP, hτ.eventually, hw.eventually] with t ht htτ htw
    exact ⟨ht, htτ, htw⟩
  obtain ⟨U, hU, hOpen, haU⟩ := mem_nhds_iff.mp h
  have h₁ : ContinuousOn (fun z => ((τ z : ℍ) : ℂ)) U :=
    fun t ht => (hU ht).2.1.continuousAt.continuousWithinAt
  have h₂ : ContinuousOn w U := fun t ht => (hU ht).2.2.continuousAt.continuousWithinAt
  have h₃ : Continuous (fun t : U => τ t) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact continuousOn_iff_continuous_domRestrict.mp h₁
  exact ⟨U, hOpen, haU, ⟨fun t => τ t, h₃⟩,
    ⟨fun t => w t, continuousOn_iff_continuous_domRestrict.mp h₂⟩,
    fun t => (hU t.property).1⟩

private theorem cubicUniformization_continuous :
    Continuous (fun u : S.pt ℂ × ℂ => C.e u.1 u.2) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact (C.hol_e (a := u) regAt_fst regAt_snd).continuousAt

/-- For a continuous choice of the two periods over a compact probe, the
joint projective uniformization is a product homeomorphism over that probe.
Period choices are only required on the probe itself. -/
theorem exists_cubicProbeTrivialization {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [T2Space (C.space.X.pt ℂ)]
    (b : C(T, S.pt ℂ)) (τ : C(T, ℍ)) (w : C(T, ℂ))
    (h : ∀ t, C.Pattern (b t) (τ t) (w t)) :
    ∃ e : (T × (UnitAddCircle × UnitAddCircle)) ≃ₜ
        {u : T × C.space.X.pt ℂ // C.space.π.pt u.2 = b u.1},
      ∀ t x, (e (t, realTorusQuotient x)).val =
        (t, C.e (b t) (w t * latticeRealCoordinates (τ t) x)) := by
  let f (t : T) (x : ℝ × ℝ) := C.e (b t) (w t * latticeRealCoordinates (τ t) x)
  refine exists_realTorus_productHomeomorph b C.space.π.pt f ?_ (fun t x => C.π_e ..)
    ?_ ?_
  · have hτ : Continuous (fun t => ((τ t : ℍ) : ℂ)) := UpperHalfPlane.continuous_coe.comp τ.continuous
    have hf : Continuous (fun u : T × (ℝ × ℝ) =>
        w u.1 * latticeRealCoordinates (τ u.1) u.2) := by
      unfold latticeRealCoordinates
      exact (w.continuous.comp continuous_fst).mul
        (((Complex.continuous_ofReal.comp continuous_snd.fst).mul (hτ.comp continuous_fst)).add
          (Complex.continuous_ofReal.comp continuous_snd.snd))
    exact (cubicUniformization_continuous C).comp ((b.continuous.comp continuous_fst).prodMk hf)
  · intro t u hu
    obtain ⟨z, rfl⟩ := C.surj_e u hu
    obtain ⟨x, hx⟩ := latticeRealCoordinates_surjective (τ t) (z / w t)
    exact ⟨x, by dsimp [f]; rw [hx, mul_div_cancel₀ _ (h t).ne]⟩
  · intro t x y
    change C.e (b t) (w t * latticeRealCoordinates (τ t) x) =
      C.e (b t) (w t * latticeRealCoordinates (τ t) y) ↔ _
    rw [C.e_eq, ← mul_sub, (h t).mem]
    exact latticeRealCoordinates_sub_mem_iff (τ t) x y

end Bertrand325

