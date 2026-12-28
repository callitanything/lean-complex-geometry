module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# A basis of contractible neighbourhoods on a charted space
-/

public section

open Set Filter Metric
open scoped Topology

namespace ComplexGeometry

theorem stronglyLocallyContractible_of_real_model (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :
    StronglyLocallyContractibleSpace M where
  contractible_basis x := by
    rw [hasBasis_self]
    intro s hs
    let e := chartAt E x
    have hx : x ∈ e.source := mem_chart_source E x
    have ht : e.symm ⁻¹' s ∈ 𝓝 (e x) :=
      (e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx])
    obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (e.open_target.mem_nhds (e.map_source hx)) ht)
    let U := e.symm '' ball (e x) r
    have hU := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball (hu.trans inter_subset_left)
    refine ⟨U,hU.mem_nhds ⟨e x,mem_ball_self hr,e.left_inv hx⟩,?_,
      image_subset_iff.mpr (hu.trans inter_subset_right)⟩
    let H : ball (e x) r ≃ₜ U :=
      e.symm.homeomorphOfImageSubsetSource (hu.trans inter_subset_left) rfl
    exact H.contractibleSpace_iff.mp
      ((convex_ball (e x) r).contractibleSpace ⟨e x,mem_ball_self hr⟩)

theorem locallyContractible_of_real_model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] : LocallyContractibleSpace M := by
  let := stronglyLocallyContractible_of_real_model E M
  exact StronglyLocallyContractibleSpace.locallyContractible

end ComplexGeometry
