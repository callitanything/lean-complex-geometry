module

public import ComplexGeometry.Sheaf.DirectImage.Edge.ImageCycleClass
import ComplexGeometry.Algebra.LinearMap.CokernelInclusion
public import ComplexGeometry.Sheaf.Derived.Presentation.FirstBoundaryRows
import ComplexGeometry.Sheaf.Cohomology.CohomologyShift
import ComplexGeometry.Sheaf.Cohomology.InjectiveAcyclic

/-!
# Classes of pushed boundaries and the first row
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

namespace DirectImage

local notation "σ" => holomorphicStructureMap hp
local notation "P" => holomorphicPushforward hp
variable (J : InjectiveResolution A)

/-- The first row represents the classes from the base. -/
theorem surjective_firstRow_δ :
    Surjective (moduleCohomologyδ (firstRow_shortExact σ J) 0) :=
  surjective_moduleCohomologyδ (firstRow_shortExact σ J)
    (subsingleton_moduleCohomology_pushforward_of_injective hp (term J 0)) 0

theorem firstRow_factor :
    (moduleCohomologyMap 0 (secondRow σ J).f).comp (moduleCohomologyMap 0 (firstRow σ J).g) =
    moduleCohomologyMap 0 ((P).map (proj J 0)) := by
  have hi : (firstRow σ J).g ≫ (secondRow σ J).f = (P).map (proj J 0) :=
    kernel.lift_ι _ _ _
  exact LinearMap.ext fun x ↦ (moduleCohomologyMap_comp 0 (firstRow σ J).g
    (secondRow σ J).f x).symm.trans (congrArg (fun g ↦ moduleCohomologyMap 0 g x) hi)

/-- Two boundary sections define the same class upstairs precisely
when their difference lifts to the pushed injective term. -/
theorem exact_firstRow_cycleClass :
    Function.Exact (moduleCohomologyMap 0 (firstRow σ J).g)
      ((cycleClass hp J).comp (moduleCohomologyMap 0 (secondRow σ J).f)) := by
  apply exact_of_restrict_middle (moduleCohomologyMap_injective_zero (secondRow_shortExact σ J))
  erw [firstRow_factor hp J]
  exact exact_cycleClass hp J

end DirectImage

end ComplexGeometry
