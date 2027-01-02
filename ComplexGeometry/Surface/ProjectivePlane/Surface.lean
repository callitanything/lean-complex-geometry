module

import ComplexGeometry.Surface.ProjectivePlane.Atlas
import ComplexGeometry.Surface.ProjectivePlane.Separation
import ComplexGeometry.Surface.ProjectivePlane.Compact
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.ProjectivePlane.Charts

/-!
# The projective plane as a compact complex surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module

/-- All of the structure, including the topology, comes from projective space itself. -/
theorem surface : IsCompactComplexSurface (ℂ × ℂ) ProjectivePlane :=
  ⟨planeManifold,planeT2Space,planeCompactSpace,planeConnectedSpace,by simp [finrank_prod]⟩

end ComplexGeometry.ProjectivePlane
