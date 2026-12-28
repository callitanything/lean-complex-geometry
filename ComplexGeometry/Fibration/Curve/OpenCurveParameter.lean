module

public import ComplexGeometry.Curve.Chart.CurveParameter

/-!
# Centred coordinates give an open embedding of the base neighbourhood
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] {U : Opens B} {b : B}

theorem isOpenEmbedding_curveParameter (hU : (U : Set B) ⊆ (chartAt ℂ b).source) :
    Topology.IsOpenEmbedding (fun z : U ↦ curveParameter b z.val) := by
  have hi : Topology.IsOpenEmbedding (Set.inclusion hU) :=
    Topology.IsOpenEmbedding.inclusion hU (U.isOpen.preimage continuous_subtypeVal)
  have hc := (chartAt ℂ b).isOpenEmbedding_restrict.comp hi
  have ht := (Homeomorph.subRight ((chartAt ℂ b) b)).isOpenEmbedding
  convert ht.comp hc using 1
  funext x
  simp only [Function.comp_def, Homeomorph.coe_subRight, Set.domRestrict_apply,
    curveParameter]

end ComplexGeometry
