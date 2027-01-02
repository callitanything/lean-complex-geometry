module

import ComplexGeometry.Sheaf.DirectImage.Vanishing.ProperBound
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberImageCohomology
public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk

/-!
# Cohomology of a coherent module supported on one proper fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory

variable {E F : Type*} {X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Y] [ChartedSpace F Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y] [T2Space Y]
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {b : Y}

include hp in
/-- The whole space can be noncompact. The bound is local on the target. -/
theorem eventually_subsingleton_cohomology_of_fiber (hpr : IsProperMap p) (hc : IsCoherent A)
    (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x)) :
    ∀ᶠ q in atTop, Subsingleton (moduleCohomology A q) := by
  obtain ⟨W,n,hb,h⟩ := exists_higherDirectImage_bound hp hpr b
  refine (eventually_ge_atTop n).mono fun q hq ↦ ?_
  have := h A hc q hq b hb
  exact (imageGermEquivOfFiber hp hs q).symm.surjective.subsingleton

end ComplexGeometry
