module

import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.AnalyticSet.Component.RegularComponentCover

/-!
# A criterion for irreducibility of a hypersurface
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {Z : Set M}

namespace IsAnalyticHypersurface

/-- A hypersurface is irreducible if and only if its regular locus is connected. -/
theorem irreducible_iff_connected_regularLocus (h : IsAnalyticHypersurface E Z) :
    IsIrreducibleAnalyticSubset E Z ↔ IsConnected (hypersurfaceRegularLocus E Z) := by
  constructor
  · exact h.connected_regularLocus
  · intro hc
    obtain ⟨x, hx⟩ := hc.nonempty
    have hcomp : hypersurfaceRegularLocus E Z ∈ regularComponents E Z := by
      refine ⟨x, hx, ?_⟩
      exact hc.isPreconnected.connectedComponentIn hx
    have hZ : Z ∈ analyticComponents E Z := by
      rw [h.analyticComponents_eq]
      exact ⟨hypersurfaceRegularLocus E Z, hcomp, h.closure_regularLocus⟩
    exact hZ.1.1

end IsAnalyticHypersurface

end ComplexGeometry
