module

import ComplexGeometry.Sheaf.Module.Frame.LocalFrameCriterion
import ComplexGeometry.Sheaf.Module.Frame.FrameUnit
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# A section generating the free module at every point
-/

public section

open CategoryTheory Opposite Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {s : onOpen N U}

/-- The second condition excludes a local factor vanishing at the point.
In a local frame it suffices to test the single coefficient. -/
theorem isFrame_of_no_vanishing_factor
    (hl : ∀ x : U, ∃ V : Opens X, V ≤ U ∧ x.val ∈ V ∧
      ∃ t : onOpen N V, IsFrame N t)
    (hn : ∀ (V : Opens X) (e : V ≤ U) (x : V) (r : HolomorphicFunction E V)
      (t : onOpen N V), r x = 0 → restrict N e s ≠ r • t) :
    IsFrame N s := by
  apply isFrame_of_locally_isFrame
  intro x
  obtain ⟨V, e, hx, t, ht⟩ := hl x
  refine ⟨V, e, hx, ht.of_coeff_ne_zero ?_⟩
  intro y hy
  apply (hn V e y (ht.coeff le_rfl (restrict N e s)) t hy)
  simpa only [restrict_self] using (ht.coeff_smul_frame le_rfl (restrict N e s)).symm

end HolomorphicModule

end ComplexGeometry
