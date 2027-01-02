module

import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Hypersurface equations and density in a prescribed chart

A chart line testing a period need not use the preferred chart at the
missing point. Both the local equation and density inside its zero set
are valid in that chart.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {V : Opens M}

theorem IsAnalyticComplement.equation_in_chart (h : IsAnalyticComplement E ℂ V)
    {p : M} {x : E} (hx : x ∈ (chartAt E p).target) (hn : (chartAt E p).symm x ∉ V) :
    ∃ g : E → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ y in 𝓝 x, (chartAt E p).symm y ∈ V ↔ g y ≠ 0 := by
  let e := chartAt E p
  let q := e.symm x
  have hq : q ∈ e.source := e.map_target hx
  have heq : e q = x := e.right_inv hx
  obtain ⟨f, hf, hv⟩ := h q hn
  have hchange : AnalyticAt ℂ (chartAt E q ∘ e.symm) x := by
    have hh := analyticAt_change_chart (a := p) (b := q) hq (mem_chart_source E q)
    change AnalyticAt ℂ (chartAt E q ∘ e.symm) (e q) at hh
    rwa [heq] at hh
  refine ⟨f ∘ chartAt E q ∘ e.symm, ?_, ?_⟩
  · have hfx : AnalyticAt ℂ f ((chartAt E q ∘ e.symm) x) := hf
    exact hfx.comp (f := chartAt E q ∘ e.symm) hchange
  · have ht : Tendsto e.symm (𝓝 x) (𝓝 q) := (e.continuousAt_symm hx).tendsto
    exact ht.eventually hv

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem closure_equation_in_chart {p : M} {x : E} (hx : x ∈ (chartAt E p).target)
    {g : E → ℂ} (he : ∀ᶠ y in 𝓝 x, (chartAt E p).symm y ∈ V ↔ g y ≠ 0)
    {D : Set M} (hd : (V : Set M)ᶜ ⊆ closure ((V : Set M)ᶜ ∩ D)) :
    ∀ᶠ y in 𝓝 x, g y = 0 →
      y ∈ closure ({z | g z = 0} ∩
        ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' D)) := by
  let e := chartAt E p
  filter_upwards [e.open_target.mem_nhds hx, he, eventually_eventually_nhds.mpr he] with y hy hye hloc hyzero
  have hq : e.symm y ∈ e.source := e.map_target hy
  have heq : e (e.symm y) = y := e.right_inv hy
  have hnot : e.symm y ∉ V := by
    intro hv
    exact ((hye.mp hv) hyzero)
  have hfreq := mem_closure_iff_frequently.mp (hd hnot)
  have ht : Tendsto e (𝓝 (e.symm y)) (𝓝 y) := by
    simpa only [heq] using (e.continuousAt hq).tendsto
  apply mem_closure_iff_frequently.mpr
  apply ht.frequently
  have hsource : ∀ᶠ z in 𝓝 (e.symm y), z ∈ e.source := e.open_source.mem_nhds hq
  apply (hfreq.and_eventually (hsource.and (ht.eventually hloc))).mono
  rintro z ⟨⟨hzV, hzD⟩, hzs, hze⟩
  refine ⟨?_, e.map_source hzs, ?_⟩
  · by_contra hne
    have hzV' : e.symm (e z) ∈ V := hze.mpr hne
    rw [e.left_inv hzs] at hzV'
    exact hzV hzV'
  · change e.symm (e z) ∈ D
    rw [e.left_inv hzs]
    exact hzD

end ComplexGeometry
