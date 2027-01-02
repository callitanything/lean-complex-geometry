module

import ComplexGeometry.LineBundle.Root.Presentation.Projection
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
public import ComplexGeometry.LineBundle.Root.Presentation.Basic

/-!
# The image of every fiber of the root coordinate, including zero
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

theorem image_parameter_fiber (z : ℂ) :
    D.projection '' (D.parameter ⁻¹' {z}) = f ⁻¹' {z ^ D.multiplicity} := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    change f (D.projection r) = z ^ D.multiplicity
    rw [← D.parameter_pow r, show D.parameter r = z from hr]
  · intro hx
    change f x = z ^ D.multiplicity at hx
    by_cases hz : z = 0
    · subst z
      obtain ⟨r, hr⟩ := D.surjective_projection x
      refine ⟨r, (D.parameter_eq_zero_iff r).2 ?_, hr⟩
      simp only [hr, hx, zero_pow D.positive.ne']
    · obtain ⟨r, hr, _⟩ := D.existsUnique_over_ne_zero x z hz hx.symm
      exact ⟨r, hr.2, hr.1⟩

theorem surjOn_parameter_fiber_iff {Y : Type*} {g : M → Y} {S : Set Y} (z : ℂ) :
    SurjOn (g ∘ D.projection) (D.parameter ⁻¹' {z}) S ↔
      SurjOn g (f ⁻¹' {z ^ D.multiplicity}) S := by
  rw [← D.image_parameter_fiber z]
  constructor
  · intro h y hy
    obtain ⟨x, hx, he⟩ := h hy
    exact ⟨D.projection x, ⟨x, hx, rfl⟩, he⟩
  · intro h y hy
    obtain ⟨x, ⟨r, hr, rfl⟩, he⟩ := h hy
    exact ⟨r, hr, he⟩

end RootPresentation

end ComplexGeometry
