module

public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeExact
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstEdge
public import ComplexGeometry.Sheaf.DirectImage.Edge.BaseEdge

/-!
# The kernel and dimension formula in the first Leray sequence
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite
open Oka.Grauert Oka.Grauert.Resolution

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

/-- The kernel of the first edge map, as a complex vector space. -/
def moduleBaseEdgeEquiv :
    moduleCohomology ((holomorphicPushforward hp).obj A) 1 ≃ₗ[ℂ]
      LinearMap.ker (moduleFirstEdge hp A) :=
  (LinearEquiv.ofInjective (moduleBaseEdge hp A) (injective_moduleBaseEdge hp)).trans
    (LinearEquiv.ofEq _ _ (moduleBaseEdge_exact hp).linearMap_ker_eq.symm)

theorem moduleBaseEdgeEquiv_apply (x : moduleCohomology ((holomorphicPushforward hp).obj A) 1) :
    (moduleBaseEdgeEquiv hp x).val = moduleBaseEdge hp A x := rfl

open Module

/-- The dimension formula uses only finite dimensionality in degree one
upstairs and vanishing in degree two for the ordinary direct image. -/
theorem finrank_moduleCohomology_one_of_subsingleton
    [FiniteDimensional ℂ (moduleCohomology A 1)]
    (hz : Subsingleton (moduleCohomology ((holomorphicPushforward hp).obj A) 2)) :
    finrank ℂ (moduleCohomology A 1) =
      finrank ℂ (moduleCohomology ((holomorphicPushforward hp).obj A) 1) +
      finrank ℂ (moduleCohomology (higherDirectImage hp A 1) 0) := by
  have hr := (moduleFirstEdge hp A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (moduleFirstEdge_surjective hp A hz), finrank_top,
    ← (moduleBaseEdgeEquiv hp (A := A)).finrank_eq, add_comm] at hr
  exact hr.symm

end ComplexGeometry
