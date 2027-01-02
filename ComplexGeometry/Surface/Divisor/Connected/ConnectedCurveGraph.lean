module

public import ComplexGeometry.Topology.Map.Components.IntersectionGraph
public import ComplexGeometry.Surface.Fibration.Intersection.ComponentIntersection
import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
import ComplexGeometry.AnalyticSet.Component.RegularComponentCover

/-!
# Connectedness and the graph of a compact analytic curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

/-- The simple graph of components, with one edge per intersecting pair. -/
def curveIntersectionGraph (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (S : Set X) :
    SimpleGraph ↥(analyticComponents E S) :=
  intersectionGraph (fun C : ↥(analyticComponents E S) ↦ C.val)

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] (d : finrank ℂ E = 2)

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E S) (A B : ↥(analyticComponents E S))

omit [CompactSpace X] [T2Space X] in
include h in
theorem connected_component : IsConnected A.val := by
  have ha := h.component A.property
  have hc := (ha.connected_regularLocus A.property.1.1).closure
  rwa [ha.closure_regularLocus] at hc

omit [T2Space X] in
include h in
theorem connected_curveIntersectionGraph_iff :
    (curveIntersectionGraph E S).Connected ↔ IsConnected S := by
  have := h.finite_components.to_subtype
  constructor
  · intro hc
    have he := isConnected_iUnion_of_graph (fun C : ↥(analyticComponents E S) ↦ C.val)
      hc h.connected_component
    rwa [h.iUnion_components] at he
  intro hc
  exact connected_intersectionGraph (fun C : ↥(analyticComponents E S) ↦ C.val)
    (fun C ↦ C.property.1.1.analytic.isClosed) (fun C ↦ C.property.1.1.nonempty)
    (h.iUnion_components.symm ▸ hc)

theorem componentWeight_pos_iff_adj :
    0 < h.componentWeight d A B ↔ (curveIntersectionGraph E S).Adj A B :=
  h.componentWeight_pos_iff d A B

omit [CompactSpace X] [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem no_triple_inter_of_acyclic (C : ↥(analyticComponents E S))
    (hc : (curveIntersectionGraph E S).IsAcyclic) (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) :
    A.val ∩ B.val ∩ C.val = ∅ :=
  ComplexGeometry.no_triple_inter_of_acyclic (fun D : ↥(analyticComponents E S) ↦ D.val)
    hc hab hac hbc

end IsAnalyticHypersurface

end ComplexGeometry
