module

import ComplexGeometry.Manifold.Meromorphic.RepresentPullback
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
import ComplexGeometry.Manifold.Meromorphic.Field
public import ComplexGeometry.Manifold.Meromorphic.PullbackRelation
import ComplexGeometry.Manifold.Germ.GermPersistence
import ComplexGeometry.Manifold.Meromorphic.FractionIdentity

/-!
# Detecting a meromorphic quotient on one open set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open holomorphicGerms MeromorphicFunction

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {p : X → Y} {f : meromorphicFunctions F Y} {u : meromorphicFunctions E X}

variable {ι : Type*} {L : LineCocycle E X ι} (s t : L.sections)
  (ht : Dense {x | t.val x ≠ 0}) [PreconnectedSpace X]

theorem eq_meromorphicQuotient_of_cross {a b : X → ℂ} {x : X}
    (hr : RepresentsAt E u.val a b x)
    (he : ∀ᶠ z in 𝓝 x, a z * t.val z = b z * s.val z) :
    u = meromorphicQuotient s t ht := by
  apply meromorphicFunctions.injective_germ x
  have hh := representsAt_quotient_coeff s t ht (L.mem_domain x)
  obtain ⟨ha,hb,hn,hu⟩ := hr
  have hq := (hh.iff_cross ha hb hn).mpr (by
    filter_upwards [he] with z hz
    simp only [Pi.mul_apply,coeff]
    linear_combination -L.factor (L.indexAt z) (L.indexAt x) z * hz)
  obtain ⟨_,_,_,hv⟩ := hq
  exact hu.trans hv.symm

theorem eq_meromorphicQuotient_of_pullback (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    (hs : Surjective p) (h : meromorphicFunctions.IsPullback p f u)
    {a b : Y → ℂ} {y : Y} (hr : RepresentsAt F f.val a b y)
    (he : ∀ᶠ z in 𝓝 y, ∀ x, p x = z → a z * t.val x = b z * s.val x) :
    u = meromorphicQuotient s t ht := by
  have hn : ∃ᶠ z in 𝓝 y, b z ≠ 0 := by
    obtain ⟨_,hb,hb',_⟩ := hr
    intro hz
    apply hb' ((ofFun_eq_zero_iff _).mpr ?_)
    exact hz.mono fun z hne ↦ not_not.mp hne
  obtain ⟨z,hz,h₁,h₂⟩ := (hn.and_eventually
    (hr.eventually.and (eventually_eventually_nhds.mpr he))).exists
  obtain ⟨x,rfl⟩ := hs z
  have hq := h.representsAt hp h₁ (fun hg ↦ hz hg.self_of_nhds)
  apply eq_meromorphicQuotient_of_cross s t ht hq
  filter_upwards [(hp.continuous.tendsto x).eventually h₂] with w hw
  exact hw w rfl

end ComplexGeometry.LineCocycle
