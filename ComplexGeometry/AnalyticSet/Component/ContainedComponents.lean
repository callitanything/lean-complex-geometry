module

import ComplexGeometry.AnalyticSet.Hypersurface.ContainedHypersurface
import ComplexGeometry.AnalyticSet.Arc.TransverseOrder
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Arc.TransverseArc
import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents

/-!
# Components and transverse arcs of two nested hypersurfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T Z : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {c : ℂ → X}

namespace IsAnalyticHypersurface

variable (hZ : IsAnalyticHypersurface E Z)

include hZ

theorem mem_components_of_irreducible (h : IsAnalyticHypersurface E S)
    (hc : IsIrreducibleAnalyticSubset E S) (hs : S ⊆ Z) :
    S ∈ analyticComponents E Z := by
  obtain ⟨U,hU,hu⟩ := hZ.exists_component_subset h hs hc.nonempty
  exact (Subset.antisymm hu (hU.2 ⟨hc,hs⟩ hu)) ▸ hU

theorem mem_components_iff_of_subset (h : IsAnalyticHypersurface E T) (ht : T ⊆ Z) :
    S ∈ analyticComponents E T ↔ S ∈ analyticComponents E Z ∧ S ⊆ T := by
  constructor
  · intro hs
    exact ⟨hZ.mem_components_of_irreducible (h.component hs) hs.1.1
      (hs.1.2.trans ht),hs.1.2⟩
  rintro ⟨hs,hst⟩
  exact ⟨⟨hs.1.1,hst⟩,fun U hU hu ↦ hs.2 ⟨hU.1,hU.2.trans ht⟩ hu⟩

variable (h : IsAnalyticHypersurface E T) (ht : T ⊆ Z)
  (hs : S ∈ analyticComponents E Z) (hc : IsTransverseArc E Z c) (hx : c 0 ∈ S)

include h ht hs hc hx

theorem mem_iff_component_subset : c 0 ∈ T ↔ S ⊆ T := by
  refine ⟨fun hy ↦ ?_,fun h ↦ h hx⟩
  have hU : c 0 ∈ ⋃ U ∈ analyticComponents E T, U := by
    rw [h.iUnion_analyticComponents]
    exact hy
  obtain ⟨U,hu,hcU⟩ := mem_iUnion₂.mp hU
  have hev := ((hZ.mem_components_iff_of_subset h ht).mp hu).1
  have he : U = S := hZ.eq_component_of_regular hev hs hc.mem_regularLocus hcU hx
  exact he ▸ hu.1.2

theorem transverse_of_subset (hst : S ⊆ T) : IsTransverseArc E T c := by
  obtain ⟨hc',hn⟩ := (hZ.transverse_iff_of_mem_component hs hx).mp hc
  refine (h.transverse_iff_of_mem_component
    ((hZ.mem_components_iff_of_subset h ht).mpr ⟨hs,hst⟩) hx).mpr ⟨hc',?_⟩
  exact fun U hu ↦ hn U ((hZ.mem_components_iff_of_subset h ht).mp hu).1

end IsAnalyticHypersurface

end ComplexGeometry
