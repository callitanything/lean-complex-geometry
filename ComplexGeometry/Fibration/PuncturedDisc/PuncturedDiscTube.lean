module

import ComplexGeometry.Topology.Map.Compact.TubeOnRange
import ComplexGeometry.Topology.Winding.DiscWinding
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
import ComplexGeometry.Manifold.Chart.ChartFunctions
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# The punctured tube of a function onto the unit disc
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace UpperDisc

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {f : X → ℂ} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f)
  (hr : range f = Metric.ball (0 : ℂ) 1)

include hr

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem mem_tube_iff_ne_zero (x : X) : x ∈ fiberTube hf.continuous disc ↔ f x ≠ 0 := by
  have hh : f x ∈ Metric.ball (0 : ℂ) 1 := hr ▸ mem_range_self x
  exact ⟨fun h ↦ h.1,fun hn ↦ ⟨hn,by simpa [Metric.mem_ball] using hh⟩⟩

omit [TopologicalSpace X] in
theorem disc_subset_range : (disc : Set ℂ) ⊆ range f := by
  rw [hr]
  intro z hz
  simpa [Metric.mem_ball] using hz.2

theorem isAnalyticComplement_tube : IsAnalyticComplement E ℂ (fiberTube hf.continuous disc) := by
  intro x _
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  refine ⟨f ∘ e.symm,(analyticAt_symm_chart_iff x hx).mpr (hf x),?_⟩
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  change y ∈ fiberTube hf.continuous disc ↔ f (e.symm (e y)) ≠ 0
  rw [e.left_inv hy,mem_tube_iff_ne_zero hf hr]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem nonempty_tube : (fiberTube hf.continuous disc : Set X).Nonempty := by
  obtain ⟨x,_⟩ := surjective_tubeProjection_of_subset_range hf.continuous
    (disc_subset_range hr) (proj start)
  exact ⟨x.val,x.property⟩

end UpperDisc

end ComplexGeometry
