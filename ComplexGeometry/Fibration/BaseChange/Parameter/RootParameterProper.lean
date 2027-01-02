module

import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
import ComplexGeometry.LineBundle.Root.Presentation.Projection
import ComplexGeometry.Topology.Map.Compact.ProperRangeSquare
import ComplexGeometry.Fibration.Curve.OpenCurveComposite
public import ComplexGeometry.LineBundle.Root.Presentation.Basic

/-!
# Openness and properness of the parameter on a root cover
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

variable [IsManifold 𝓘(ℂ, E) ∞ M]

theorem isOpenMap_parameter [FiniteDimensional ℂ E] (ho : IsOpenMap f) :
    IsOpenMap D.parameter := by
  apply isOpenMap_of_open_comp_to_curve D.contMDiff_parameter (g := fun z ↦ z ^ D.multiplicity)
  have he : (fun z : ℂ ↦ z ^ D.multiplicity) ∘ D.parameter = f ∘ D.projection := by
    funext r
    exact D.parameter_pow r
  rw [he]
  exact ho.comp D.isLocalDiffeomorph_projection.isOpenMap

theorem isProperMap_parameter [T2Space M] (hp : IsProperMap (Set.rangeFactorization f)) :
    IsProperMap (Set.rangeFactorization D.parameter) := by
  apply isProperMap_rangeFactorization_of_square D.contMDiff_parameter.continuous
    (continuous_id.pow D.multiplicity) D.isProperMap_projection hp
  funext r
  exact D.parameter_pow r

end RootPresentation

end ComplexGeometry
