module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstRowCycle
public import ComplexGeometry.Algebra.LinearMap.CokernelInclusion
public import ComplexGeometry.Sheaf.Derived.Presentation.FirstBoundaryRows
public import ComplexGeometry.Sheaf.DirectImage.Edge.ImageCycleClass

/-!
# Degree one classes from the base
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

/-- The map from degree one on the base to degree one on the total
space, constructed from global sections of the boundary sheaf. -/
def moduleBaseEdge (A : SheafOfModules.{0} (holomorphicStructureSheaf E X)) :
    moduleCohomology ((holomorphicPushforward hp).obj A) 1 →ₗ[ℂ] moduleCohomology A 1 :=
  linearCokernelInclusion
    (moduleCohomologyMap_exact_δ (firstRow_shortExact σ (injectiveResolution A)) 0)
    (surjective_firstRow_δ hp (injectiveResolution A))
    (exact_firstRow_cycleClass hp (injectiveResolution A))

theorem moduleBaseEdge_δ (x : moduleCohomology (boundaries σ J) 0) :
    moduleBaseEdge hp A (moduleCohomologyδ (firstRow_shortExact σ J) 0 x) =
      cycleClass hp J (moduleCohomologyMap 0 (secondRow σ J).f x) :=
  linearCokernelInclusion_apply _ _ (exact_firstRow_cycleClass hp J) x

theorem injective_moduleBaseEdge : Function.Injective (moduleBaseEdge hp A) :=
  injective_linearCokernelInclusion
    (moduleCohomologyMap_exact_δ (firstRow_shortExact σ J) 0)
    (surjective_firstRow_δ hp J) (exact_firstRow_cycleClass hp J)

end ComplexGeometry
