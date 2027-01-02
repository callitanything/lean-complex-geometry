module

public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
import ComplexGeometry.Manifold.OneForm.Holomorphic.Coordinates

/-!
# Holomorphic covectors in a neighborhood of a point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open Module Metric

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x a b : X} {α β : X → E →L[ℂ] ℂ}

/-- Test a covector field in the chart at the point in question. -/
def RegularAt (α : X → E →L[ℂ] ℂ) (x : X) : Prop :=
  ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (chartCovector α x) x

theorem RegularAt.congr (h : RegularAt α x) (he : α =ᶠ[𝓝 x] β) : RegularAt β x := by
  apply ContMDiffAt.congr_of_eventuallyEq h
  filter_upwards [he] with y hy
  rw [chartCovector, chartCovector, hy]

theorem RegularAt.chart (h : RegularAt α x) (ha : x ∈ (chartAt E a).source) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (chartCovector α a) x := by
  have hx := mem_chart_source E x
  unfold RegularAt at h
  apply (h.clm_comp (contMDiffAt_tangentCoordChange_complex ha hx)).congr_of_eventuallyEq
  filter_upwards [(chartAt E a).open_source.mem_nhds ha,
    (chartAt E x).open_source.mem_nhds hx] with y hy hy'
  exact chartCovector_change _ hy hy'

theorem regularAt_of_chart (ha : x ∈ (chartAt E a).source)
    (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (chartCovector α a) x) :
    RegularAt α x := by
  have hx := mem_chart_source E x
  apply (h.clm_comp (contMDiffAt_tangentCoordChange_complex hx ha)).congr_of_eventuallyEq
  filter_upwards [(chartAt E a).open_source.mem_nhds ha,
    (chartAt E x).open_source.mem_nhds hx] with y hy hy'
  exact chartCovector_change _ hy' hy

def inChart (α : X → E →L[ℂ] ℂ) (a : X) : E → E →L[ℂ] ℂ :=
  chartCovector α a ∘ (chartAt E a).symm

theorem RegularAt.inChart (h : RegularAt α x) (ha : x ∈ (chartAt E a).source) :
    ContDiffAt ℂ ∞ (inChart α a) (chartAt E a x) := by
  have hs : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E a).symm (chartAt E a x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a)
      ((chartAt E a).map_source ha)
  exact ((h.chart ha).comp_of_eq hs ((chartAt E a).left_inv ha)).contDiffAt

theorem inChart_apply (ha : x ∈ (chartAt E a).source) :
    inChart α a (chartAt E a x) = chartCovector α a x := by
  rw [inChart, comp_apply, (chartAt E a).left_inv ha]

theorem inChart_congr (he : α =ᶠ[𝓝 x] β) (ha : x ∈ (chartAt E a).source) :
    inChart α a =ᶠ[𝓝 (chartAt E a x)] inChart β a := by
  have hh := (chartAt E a).tendsto_symm ha
  filter_upwards [hh.eventually he] with y hy
  simp only [inChart,comp_apply,chartCovector,hy]

end ComplexGeometry.HolomorphicDeRham
