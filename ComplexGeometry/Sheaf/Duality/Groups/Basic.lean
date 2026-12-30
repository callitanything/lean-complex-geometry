module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Derived
public import ANNS.ChapterIII.SerreSheafGroup

/-!
# Cohomology groups in the transferred atlas
-/

@[expose] public section

open scoped ContDiff Manifold
open ComplexGeometry.ANNSComparison
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
noncomputable section
namespace ComplexGeometry.SerreDuality

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))

open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry.CartanSerre

set_option backward.isDefEq.respectTransparency false in
def groupComparison (q : ℕ) :
    Serre.Group (coordinateAtlas E M e) (changeBase E M e N) q ≃ₗ[ℂ] moduleCohomology N q := by
  let _ := scalarModule (changeBase E M e N) (coordinateAtlas E M e).object.scalar q
  exact (derivedEquiv E M e N q)

end ComplexGeometry.SerreDuality
