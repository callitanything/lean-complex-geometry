module

import ComplexGeometry.Curve.Chart.CurveCharts
import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity
import ComplexGeometry.Manifold.Canonical.Section.PowerModule
import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Open mapping to a complex curve

The map can have critical points. Local constancy at a single point
would imply constancy on the entire connected source.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace M] [T2Space B]

include hp

/-- Identity with a constant map to a curve propagates from any open germ. -/
theorem eq_const_of_eventuallyEq_curve {x : M} {b : B}
    (h : p =ᶠ[𝓝 x] fun _ ↦ b) : ∀ y, p y = b := by
  classical
  let := ChartedSpace.locallyConnectedSpace E M
  let Z : Set M := interior {y | p y = b}
  have hZo : IsOpen Z := isOpen_interior
  have hclosed : IsClosed {y : M | p y = b} := isClosed_eq hp.continuous continuous_const
  have hZc : IsClosed Z := by
    apply isClosed_of_closure_subset
    intro y hy
    have hyb : p y = b := (closure_minimal interior_subset hclosed) hy
    have hyn : p ⁻¹' (chartAt ℂ b).source ∈ 𝓝 y :=
      hp.continuous.continuousAt.preimage_mem_nhds
        ((chartAt ℂ b).open_source.mem_nhds (hyb ▸ mem_chart_source ℂ b))
    obtain ⟨U, hUS, hUo, hyU, hUc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance y _ hyn
    let W : Opens M := ⟨U, hUo⟩
    let : PreconnectedSpace W := (isPreconnected_iff_preconnectedSpace.mp hUc.isPreconnected)
    obtain ⟨z, hzU, hzZ⟩ := mem_closure_iff_nhds.mp hy U (hUo.mem_nhds hyU)
    let f : W → ℂ := fun t ↦ chartAt ℂ b (p t.val) - chartAt ℂ b b
    have hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f := by
      have hpt := hp.comp (contMDiff_subtypeVal (U := W))
      intro t
      exact ((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) (hUS t.property)).comp t
        (hpt t)).sub contMDiffAt_const
    have he : f =ᶠ[𝓝 (⟨z, hzU⟩ : W)] 0 := by
      filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp hzZ)] with t ht
      change p t.val = b at ht
      simp [f, ht]
    have hf0 : f = 0 := canonicalPower_eq_zero_of_eventuallyEq
      ((mem_canonicalPower_zero_iff (E := E)).mpr hf) he
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hUo.mem_nhds hyU] with t ht
    have ht0 := congrFun hf0 (⟨t, ht⟩ : W)
    have heq : chartAt ℂ b (p t) = chartAt ℂ b b := sub_eq_zero.mp ht0
    exact (chartAt ℂ b).injOn (hUS ht) (mem_chart_source ℂ b) heq
  have hxZ : x ∈ Z := mem_interior_iff_mem_nhds.mpr h
  have hZ : Z = univ := (show IsClopen Z from ⟨hZc, hZo⟩).eq_univ ⟨x, hxZ⟩
  intro y
  exact interior_subset (hZ ▸ mem_univ y)

/-- A nonconstant holomorphic map to a smooth curve is open. -/
theorem isOpenMap_of_nonconstant_to_curve (hn : ∃ x y, p x ≠ p y) :
    IsOpenMap p := by
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  let e := chartAt E x
  let d := chartAt ℂ (p x)
  have hex : x ∈ e.source := mem_chart_source E x
  have hdx : p x ∈ d.source := mem_chart_source ℂ (p x)
  have hz : e x ∈ e.target := e.map_source hex
  have hb : p (e.symm (e x)) ∈ d.source := by rw [e.left_inv hex]; exact hdx
  have han : AnalyticAt ℂ (d ∘ p ∘ e.symm) (e x) := analyticAt_curveChart hp x (p x) hz hb
  rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · have hlocal : p =ᶠ[𝓝 x] fun _ ↦ p x := by
      have hchart := (e.continuousAt hex).tendsto.eventually hconst
      have hnear := hp.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hdx)
      filter_upwards [hchart, e.open_source.mem_nhds hex, hnear] with y hy hys hyd
      apply d.injOn hyd hdx
      simpa only [Function.comp_apply, e.left_inv hys, e.left_inv hex] using hy
    have hglobal := eq_const_of_eventuallyEq_curve hp hlocal
    obtain ⟨u, v, huv⟩ := hn
    exact (huv ((hglobal u).trans (hglobal v).symm)).elim
  · have hin : map e (𝓝 x) = 𝓝 (e x) := e.map_nhds_eq hex
    change 𝓝 (d (p (e.symm (e x)))) ≤ map (d ∘ p ∘ e.symm) (𝓝 (e x)) at hopen
    rw [e.left_inv hex, ← hin, ← map_map, ← map_map] at hopen
    have hm := map_mono (m := d.symm) hopen
    have hout : map d.symm (𝓝 (d (p x))) = 𝓝 (p x) := by
      simpa [d.left_inv hdx] using d.symm.map_nhds_eq (d.map_source hdx)
    rw [hout, map_map, map_map, map_map, map_map] at hm
    have hevent : (d.symm ∘ ((d ∘ p) ∘ e.symm) ∘ e) =ᶠ[𝓝 x] p := by
      have hnear := hp.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hdx)
      filter_upwards [e.open_source.mem_nhds hex, hnear] with y hy hpy
      simp only [Function.comp_apply, e.left_inv hy, d.left_inv hpy]
    have hevent' : ((((d.symm ∘ d) ∘ p) ∘ e.symm) ∘ e) =ᶠ[𝓝 x] p := by
      simpa only [Function.comp_assoc] using hevent
    rw [map_congr hevent'] at hm
    exact hm

end ComplexGeometry
