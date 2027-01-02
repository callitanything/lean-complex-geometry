module

import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
import ComplexGeometry.LineBundle.Root.Presentation.Projection
public import ComplexGeometry.LineBundle.Root.Presentation.Basic

/-!
# The image of the root coordinate
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

theorem range_parameter :
    range D.parameter = (fun z : ℂ ↦ z ^ D.multiplicity) ⁻¹' range f := by
  ext z
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨D.projection r, (D.parameter_pow r).symm⟩
  · rintro ⟨x, hx⟩
    by_cases hz : z = 0
    · subst z
      obtain ⟨r, hr⟩ := D.surjective_projection x
      refine ⟨r, (D.parameter_eq_zero_iff r).2 ?_⟩
      simp only [hr, hx, zero_pow D.positive.ne']
    · obtain ⟨r, hr, _⟩ := D.existsUnique_over_ne_zero x z hz hx.symm
      exact ⟨r, hr.2⟩

end RootPresentation

end ComplexGeometry
