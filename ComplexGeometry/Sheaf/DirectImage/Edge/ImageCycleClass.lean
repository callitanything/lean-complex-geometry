module

public import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
public import ComplexGeometry.Sheaf.DirectImage.PushforwardSections
public import Oka.ModuleDimensionShift
import ComplexGeometry.Sheaf.Cohomology.CohomologyShift
import ComplexGeometry.Sheaf.Cohomology.InjectiveAcyclic

/-!
# Classes of global cycles in the pushforward resolution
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
  (J : InjectiveResolution A)

namespace DirectImage

local notation "P" => holomorphicPushforward hp

/-- A global section of the pushed first syzygy gives a cohomology class upstairs. -/
def cycleClass : moduleCohomology ((P).obj (syz J 1)) 0 →ₗ[ℂ] moduleCohomology A 1 :=
  (moduleCohomologyδ (row_exact J 0) 0).comp (modulePushforwardZero hp (syz J 1)).symm.toLinearMap

theorem cycleClass_apply (x : moduleCohomology (syz J 1) 0) :
    cycleClass hp J (modulePushforwardZero hp (syz J 1) x) =
      moduleCohomologyδ (row_exact J 0) 0 x := by
  exact congrArg (moduleCohomologyδ (row_exact J 0) 0)
    ((modulePushforwardZero hp (syz J 1)).symm_apply_apply x)

theorem surjective_cycleClass : Surjective (cycleClass hp J) :=
  (surjective_moduleCohomologyδ (row_exact J 0) (subsingleton_moduleCohomology_of_injective
    (term J 0)) 0).comp (modulePushforwardZero hp (syz J 1)).symm.surjective

theorem exact_cycleClass :
    Function.Exact (moduleCohomologyMap 0 ((P).map (proj J 0))) (cycleClass hp J) := by
  intro x
  obtain ⟨y,rfl⟩ := (modulePushforwardZero hp (syz J 1)).surjective x
  rw [cycleClass_apply]
  refine (moduleCohomologyMap_exact_δ (row_exact J 0) 0 y).trans ?_
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨modulePushforwardZero hp (term J 0) z,
      (modulePushforwardZero_naturality hp (proj J 0) z).symm⟩
  · rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := (modulePushforwardZero hp (term J 0)).surjective z
    exact ⟨w,(modulePushforwardZero hp (syz J 1)).injective
      ((modulePushforwardZero_naturality hp (proj J 0) w).trans hz)⟩

end DirectImage

end ComplexGeometry
