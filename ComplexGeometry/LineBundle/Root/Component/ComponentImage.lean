module

import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfaceImage
import ComplexGeometry.LineBundle.Root.Cover.ConnectedRootCover
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
import ComplexGeometry.LineBundle.Root.Presentation.Projection

/-!
# Images of the components of the lifted central fiber
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

theorem image_component_parameter (hz : IsAnalyticHypersurface E (f ⁻¹' {0}))
    (hi : IsIrreducibleAnalyticSubset E (f ⁻¹' {0}))
    {S : Set D.Cover} (hs : S ∈ analyticComponents E (D.parameter ⁻¹' {0})) :
    D.projection '' S = f ⁻¹' {0} := by
  rw [D.preimage_zero] at hs
  exact hz.image_component_preimage hi D.isLocalDiffeomorph_projection
    D.isProperMap_projection.isClosedMap hs

end RootPresentation

end ComplexGeometry
