module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Cohomology
public import ANNS.ChapterIII.CartanSerreScalars

/-!
# Derived cohomology in the transferred atlas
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
open ANNS.ChapterII AnalyticGeometry.CartanSerre Oka.Grauert.Serre

/-- Compare ANNS derived cohomology with module cohomology in any degree. -/
def derivedEquiv (q : ℕ) :
    let _ := scalarModule (changeBase E M e N) (coordinateAtlas E M e).object.scalar q
    (Underlying.D _ q).obj (changeBase E M e N) ≃ₗ[ℂ] moduleCohomology N q := by
  let _ := scalarModule (changeBase E M e N) (coordinateAtlas E M e).object.scalar q
  let _ := complexModule (coordinateAtlas E M e).object.scalar (changeBase E M e N) q
  exact (linearComparison (changeBase E M e N) (coordinateAtlas E M e).object.scalar q).trans
    (cohomologyEquiv E M e N q)

end ComplexGeometry.ANNSComparison
