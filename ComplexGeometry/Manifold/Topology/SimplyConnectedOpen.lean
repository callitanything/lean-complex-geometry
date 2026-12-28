module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Simply connected coordinate neighbourhoods

A chart restricted to an open ball in its target gives a simply
connected neighbourhood of the point.
-/

public section

open Function Set
open scoped Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B]

/-- No separation or countability assumption on the manifold is required. -/
theorem exists_simplyConnected_open_of_real_model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E B] (b : B) :
    ∃ U : Set B, b ∈ U ∧ IsOpen U ∧ IsSimplyConnected U := by
  let e := chartAt E b
  have hb : b ∈ e.source := mem_chart_source E b
  have htarget : e b ∈ e.target := e.map_source hb
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds htarget)
  let U : Set B := e.symm '' Metric.ball (e b) r
  refine ⟨U, ?_, ?_, ?_⟩
  · exact ⟨e b, Metric.mem_ball_self hr, e.left_inv hb⟩
  · exact e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub
  · let : ContractibleSpace (Metric.ball (e b) r) :=
      (convex_ball (e b) r).contractibleSpace ⟨e b, Metric.mem_ball_self hr⟩
    let : SimplyConnectedSpace (Metric.ball (e b) r) := SimplyConnectedSpace.ofContractible _
    let H := e.symm.homeomorphOfImageSubsetSource hsub (rfl : e.symm '' Metric.ball (e b) r = U)
    exact H.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance

end ComplexGeometry
