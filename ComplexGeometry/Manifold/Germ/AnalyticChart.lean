module

import ComplexGeometry.Manifold.Chart.ChartFunctions
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Scalar holomorphic germs in arbitrary charts

Over the complex numbers smoothness of a germ gives analyticity on a
neighborhood. The chosen chart need not be centered at the point.
-/

public section

open Filter Set IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {x : M} {f : M → ℂ}

theorem eventually_contMDiffAt_scalar (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f y := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have ha : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    (analyticAt_symm_chart_iff x hx).mpr hf
  have hn := (e.continuousAt hx).tendsto.eventually ha.eventually_analyticAt
  filter_upwards [hn, e.open_source.mem_nhds hx] with y hy hys
  exact (analyticAt_symm_chart_iff x hys).mp hy

theorem analyticAt_change_chart {a b : M} (ha : x ∈ (chartAt E a).source)
    (hb : x ∈ (chartAt E b).source) :
    AnalyticAt ℂ (chartAt E b ∘ (chartAt E a).symm) (chartAt E a x) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact (analyticAt_symm_chart_iff a ha).mpr
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hb)

end ComplexGeometry
