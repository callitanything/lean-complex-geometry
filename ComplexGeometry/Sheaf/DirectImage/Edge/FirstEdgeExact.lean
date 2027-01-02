module

public import ComplexGeometry.Sheaf.DirectImage.Edge.BaseEdge
import ComplexGeometry.Sheaf.DirectImage.Edge.EdgeCycleClass
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstEdge
import ComplexGeometry.Sheaf.Derived.Presentation.FirstRowCycle

/-!
# The degree one Leray exact sequence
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

open DirectImage
local notation "σ" => holomorphicStructureMap hp
local notation "J" => injectiveResolution A

theorem exact_boundary_cycle_edge :
    Function.Exact (moduleCohomologyMap 0 (secondRow σ J).f)
      ((moduleFirstEdge hp A).comp (cycleClass hp J)) := by
  intro x
  let e := moduleCohomologyEquiv 0 (Cech.iso σ J 1)
  refine Iff.trans ?_ (moduleCohomologyMap_exact (secondRow_shortExact σ J) 0 x)
  constructor
  · intro hx
    exact (edge_cycleClass hp x).symm.trans ((congrArg e hx).trans (map_zero e))
  · intro hx
    exact e.injective ((edge_cycleClass hp x).trans (hx.trans (map_zero e).symm))

/-- Exactness of the degree-one Leray sequence at the total space,
without a vanishing assumption on the direct image. -/
theorem moduleBaseEdge_exact :
    Function.Exact (moduleBaseEdge hp A) (moduleFirstEdge hp A) :=
  linearCokernelInclusion_exact (moduleCohomologyMap_exact_δ (firstRow_shortExact σ J) 0)
    (surjective_firstRow_δ hp J) (exact_firstRow_cycleClass hp J)
    (surjective_cycleClass hp J) (exact_boundary_cycle_edge hp)

end ComplexGeometry
