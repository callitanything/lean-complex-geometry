module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import Oka.CohomologyScalars

/-!
# Scalar actions on cohomology after change of rings
-/

@[expose] public section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
open Oka.Grauert.Serre

/-- Multiplication by a constant acts on the underlying sheaf by the original scalar map. -/
theorem mult_scalar (z : ℂ) :
    mult (changeBase E M e N) ((coordinateAtlas E M e).object.scalar z) =
    additiveSheafMap (scalarEnd N z) := by
  ext U s
  rfl

/-- The additive cohomology comparison respects the two complex scalar actions. -/
def cohomologyEquiv (q : ℕ) :
    let _ := complexModule (coordinateAtlas E M e).object.scalar (changeBase E M e N) q
    ((SheafOfModules.toSheaf _).obj (changeBase E M e N)).H q ≃ₗ[ℂ] moduleCohomology N q := by
  let _ := complexModule (coordinateAtlas E M e).object.scalar (changeBase E M e N) q
  exact {
    toFun := fun x ↦ x
    invFun := fun x ↦ x
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := by
      intro c x
      change Sheaf.H.map (mult (changeBase E M e N) ((coordinateAtlas E M e).object.scalar c)) q x =
        Sheaf.H.map (additiveSheafMap (scalarEnd N c)) q x
      exact congrArg (fun φ : additiveSheaf N ⟶ additiveSheaf N ↦ Sheaf.H.map φ q x)
        (mult_scalar E M e N c) }

end ComplexGeometry.ANNSComparison
