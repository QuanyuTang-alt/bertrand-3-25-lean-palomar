module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Unif
public import OAI.NumberTheory.Transcendence.Geo.An.Eval

@[expose] public noncomputable section

namespace Bertrand325

open AlgebraicGeometry Filter Topology UpperHalfPlane
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Continuous complex-point parameters have an oriented period frame on
a neighborhood of each point, anchored at a chosen lattice basis. -/
theorem cubicPattern_exists_locally_continuous {S : Scheme.{0}} (C : Cubic S)
    {T : Type} [TopologicalSpace T] (b : C(T, S.pt ℂ)) (a : T)
    {τ : ℍ} {w : ℂ} (h : C.Pattern (b a) τ w) :
    ∃ (U : Set T) (_ : IsOpen U) (ha : a ∈ U) (z : C(U, ℍ)) (v : C(U, ℂ)),
      z ⟨a,ha⟩ = τ ∧ v ⟨a,ha⟩ = w ∧ ∀ t : U, C.Pattern (b t) (z t) (v t) := by
  let u (t : T) := ((b t).eval C.p, (b t).eval C.q)
  have hu : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((Scheme.pt.continuousAt_eval (C.rp _ trivial)).comp b.continuous.continuousAt).prodMk
      ((Scheme.pt.continuousAt_eval (C.rq _ trivial)).comp b.continuous.continuousAt)
  obtain ⟨g,hg,l,r⟩ := (weave_iso τ h.ne).exists_inverse
  have e : weave τ w = u a := (C.pattern_iff.mp h).2
  dsimp at hg r
  rw [e] at hg r
  have ha : g (u a) = ((τ:ℂ),w) := by rw [← e]; exact l.eq_of_nhds
  let z (t : T) := (g (u t)).1
  let v (t : T) := (g (u t)).2
  have hz : ContinuousAt z a := (hg.continuousAt.comp hu.continuousAt).fst
  have hv : ContinuousAt v a := (hg.continuousAt.comp hu.continuousAt).snd
  have e₁ : z a = (τ : ℂ) := congrArg Prod.fst ha
  have e₂ : v a = w := congrArg Prod.snd ha
  have hz' : ∀ᶠ t in 𝓝 a, z t ∈ upperHalfPlaneSet := by
    have h₀ : z a ∈ upperHalfPlaneSet := e₁.symm ▸ τ.2
    exact hz.eventually (isOpen_upperHalfPlaneSet.mem_nhds h₀)
  have hv' : ∀ᶠ t in 𝓝 a, v t ≠ 0 := hv.eventually_ne (e₂.symm ▸ h.ne)
  have hp : ∀ᶠ t in 𝓝 a, g (u t) ∈ {c : ℂ × ℂ | c.1 ∈ upperHalfPlaneSet ∧ c.2 ≠ 0} := by
    exact hz'.and hv'
  have hf : ∀ᶠ t in 𝓝 a, HolAt g (u t) := hu.continuousAt.eventually hg.eventually
  have hh : ∀ᶠ t in 𝓝 a, weave ((g (u t)).1) ((g (u t)).2) = u t :=
    hu.continuousAt.eventually r
  obtain ⟨U,hU,hOpen,haU⟩ := mem_nhds_iff.mp (hp.and (hf.and hh))
  let Z (t : U) : ℍ := ⟨z t, (hU t.property).1.1⟩
  let V (t : U) := v t
  have hZ : Continuous Z := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (((hU t.property).2.1.continuousAt.comp hu.continuousAt).fst).comp
      continuous_subtype_val.continuousAt
  have hV : Continuous V := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (((hU t.property).2.1.continuousAt.comp hu.continuousAt).snd).comp
      continuous_subtype_val.continuousAt
  refine ⟨U,hOpen,haU,⟨Z,hZ⟩,⟨V,hV⟩,UpperHalfPlane.ext e₁,e₂,?_⟩
  intro t
  exact C.pattern_iff.mpr ⟨(hU t.property).1.2,(hU t.property).2.2⟩

end Bertrand325
