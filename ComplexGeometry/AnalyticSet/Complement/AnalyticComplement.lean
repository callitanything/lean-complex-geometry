module

import ComplexGeometry.Analysis.Hypersurface.Path.AnalyticTrace
public import Mathlib.Geometry.Manifold.ChartedSpace
public import ComplexGeometry.Topology.Connectedness.ConnectedTrace
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import ComplexGeometry.Topology.Connectedness.TraceConnected
import ComplexGeometry.Topology.Period.Cocycle.PeriodBoundary

/-!
# Open sets locally given by the nonvanishing of analytic functions

The local equation may be vector-valued and may have repeated factors.
An identically zero germ is allowed. We exclude it on a connected
ambient space once the open set is nonempty.
-/

@[expose] public section

open Set Function Filter TopologicalSpace
open scoped Topology

namespace ComplexGeometry

variable {X : Type*} [TopologicalSpace X]

/-- In a chart at each missing point the complement is the zero set of
a germ of an analytic map. -/
def IsAnalyticComplement (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] [NormedAddCommGroup F] [NormedSpace ℂ F] (U : Opens X) : Prop :=
  ∀ x ∉ U, ∃ g : E → F, AnalyticAt ℂ g (chartAt E x x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ U ↔ g (chartAt E x y) ≠ 0

namespace IsAnalyticComplement

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {U : Opens X} (h : IsAnalyticComplement E F U)

include h

theorem exists_ball {x : X} (hx : x ∉ U) :
    let e := chartAt E x
    ∃ (V : Opens E) (g : E → F), e x ∈ V ∧ Convex ℝ (V : Set E) ∧
      (V : Set E) ⊆ e.target ∧ AnalyticOnNhd ℂ g (V : Set E) ∧
      ∀ t ∈ V, e.symm t ∈ U ↔ g t ≠ 0 := by
  let e := chartAt E x
  obtain ⟨g, hg, he⟩ := h x hx
  have hx' : x ∈ e.source := mem_chart_source E x
  have ht := e.map_source hx'
  have hs : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx'] using (e.continuousAt_symm ht).tendsto
  have hw : ∀ᶠ t in 𝓝 (e x), t ∈ e.target ∧ AnalyticAt ℂ g t ∧
      (e.symm t ∈ U ↔ g t ≠ 0) := by
    filter_upwards [e.open_target.mem_nhds ht, hg.eventually_analyticAt, hs.eventually he]
      with t hte ha hU
    exact ⟨hte, ha, by simpa only [show chartAt E x = e from rfl, e.right_inv hte] using hU⟩
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hw
  exact ⟨⟨Metric.ball (e x) r, Metric.isOpen_ball⟩, g, Metric.mem_ball_self hr,
    convex_ball _ _, fun _ ht ↦ (hb ht).1, fun _ ht ↦ (hb ht).2.1, fun _ ht ↦ (hb ht).2.2⟩

theorem isOpen_closure : IsOpen (closure (U : Set X)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases hxu : x ∈ U
  · exact mem_of_superset (U.isOpen.mem_nhds hxu) subset_closure
  let e := chartAt E x
  obtain ⟨V, g, hm, hc, hv, hg, he⟩ := h.exists_ball hxu
  have hw := (e.isOpen_inter_preimage V.isOpen).mem_nhds
    (show x ∈ e.source ∩ e ⁻¹' (V : Set E) from ⟨mem_chart_source E x, hm⟩)
  obtain ⟨z, ⟨hzs, hzv⟩, hz⟩ := mem_closure_iff_nhds.mp hx _ hw
  have hn : g (e z) ≠ 0 :=
    (he _ hzv).mp (by rw [show chartAt E x = e from rfl, e.left_inv hzs]; exact hz)
  apply mem_of_superset hw
  rintro y ⟨hys, hyv⟩
  by_contra hy
  have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hys] using (e.continuousAt_symm (hv hyv)).tendsto
  have heq : g =ᶠ[𝓝 (e y)] 0 := by
    filter_upwards [V.isOpen.mem_nhds hyv,
      ht (isClosed_closure.isOpen_compl.mem_nhds hy)] with t htv hty
    exact of_not_not fun hne ↦ hty (subset_closure ((he _ htv).mpr hne))
  exact hn (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc.isPreconnected hyv heq hzv)

variable [PreconnectedSpace X] (hn : (U : Set X).Nonempty)
include hn

theorem dense : Dense (U : Set X) := by
  rw [dense_iff_closure_eq]
  exact (show IsClopen (closure (U : Set X)) from ⟨isClosed_closure, h.isOpen_closure⟩).eq_univ
    (hn.mono subset_closure)

theorem connectedTrace : HasConnectedTrace (U : Set X) := by
  have := ChartedSpace.locallyPathConnectedSpace E X
  have : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  apply hasConnectedTrace_of_complement U.isOpen
  intro x hx W hw
  obtain ⟨g, hg, he⟩ := h x hx
  let e := chartAt E x
  have he' : x ∈ e.source := mem_chart_source E x
  have hn' : ¬ g =ᶠ[𝓝 (e x)] 0 := by
    intro hzero
    obtain ⟨y, ⟨hy, hy'⟩, hyu⟩ := mem_closure_iff_nhds.mp (h.dense hn x) _
      (he.and (hzero.comp_tendsto (e.continuousAt he').tendsto))
    exact hy.mp hyu hy'
  exact exists_pathConnected_trace_analytic e he' hg hn' he hw

theorem pathConnected : PathConnectedSpace U := by
  have : Nonempty X := hn.to_subtype.map Subtype.val
  have : ConnectedSpace X := ⟨‹Nonempty X›⟩
  exact (h.connectedTrace hn).pathConnected

end IsAnalyticComplement

end ComplexGeometry
