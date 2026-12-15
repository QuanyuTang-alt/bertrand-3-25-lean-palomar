module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Unif

@[expose] public noncomputable section

open AlgebraicGeometry Filter Topology PeriodPair UpperHalfPlane
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic

variable {S : Scheme.{0}} (C : Cubic S)
  {A : Type} [TopologicalSpace A] [Plots A] {b : A → S.pt ℂ} {a : A}
  {τ : ℍ} {w : ℂ}

/-- The coefficients lift near the anchor to the branch with the prescribed
marked lattice, including its prescribed scaling. -/
theorem local_pattern_at (hb : HolAt b a) (hw : C.Pattern (b a) τ w) :
    ∃ (z : A → ℍ) (s : A → ℂ), z a = τ ∧ s a = w ∧
      HolAt (fun t => (z t : ℂ)) a ∧ HolAt s a ∧
      ∀ᶠ t in 𝓝 a, C.Pattern (b t) (z t) (s t) := by
  let u t := ((b t).eval C.p, (b t).eval C.q)
  have hu : HolAt u a :=
    ((C.rp _ trivial).holAt_eval.comp hb).prodMk ((C.rq _ trivial).holAt_eval.comp hb)
  obtain ⟨g,hg,l,r⟩ := (weave_iso τ hw.ne).exists_inverse
  have e : weave τ w = u a := ((C.pattern_iff).mp hw).2
  dsimp at hg r
  rw [e] at hg r
  have ha : g (u a) = ((τ:ℂ),w) := by rw [← e]; exact l.eq_of_nhds
  let v t := (g (u t)).1
  let z t := ofComplex (v t)
  let s t := (g (u t)).2
  have hv : HolAt v a := (hg.comp hu).fst
  have hs : HolAt s a := (hg.comp hu).snd
  have hva : v a = (τ : ℂ) := congrArg Prod.fst ha
  have hza : z a = τ := by
    apply UpperHalfPlane.ext
    simp [z, hva]
  have hsa : s a = w := congrArg Prod.snd ha
  have eq : v =ᶠ[𝓝 a] fun t => (z t : ℂ) := by
    have tt : Tendsto v (𝓝 a) (𝓝 (τ:ℂ)) := by
      rw [← hva]
      exact hv.continuousAt
    filter_upwards [tt.eventually (nearby_tau τ)] with t ht
    obtain ⟨_,ht⟩ := ht
    simp [z,ht]
  refine ⟨z,s,hza,hsa,hv.congr eq,hs,?_⟩
  have hne : s a ≠ 0 := by rw [hsa]; exact hw.ne
  filter_upwards [eq,hu.continuousAt.eventually r,hs.continuousAt.eventually_ne hne] with t he hr hn
  exact C.pattern_iff.mpr ⟨hn,by rw [← he]; exact hr⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic
