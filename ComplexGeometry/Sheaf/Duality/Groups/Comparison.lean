module

public import ComplexGeometry.Sheaf.Comparison.ANNS.InternalHom.Cohomology
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.DualBound
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation
public import ANNS.ChapterIII.SerreSheafGroup

/-!
# Identifying the cohomology groups in Serre duality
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
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
variable {ι : Type*} (L : LineCocycle E M ι)

set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false

def groupComparison (q : ℕ) :
    Serre.Group (coordinateAtlas E M e) (changeBase E M e N) q ≃ₗ[ℂ] moduleCohomology N q := by
  let _ := scalarModule (changeBase E M e N) (coordinateAtlas E M e).object.scalar q
  exact (derivedEquiv E M e N q)

def groupDualLine (q : ℕ) :
    Serre.Group (coordinateAtlas E M e) (DualSheaf E M e L) q ≃ₗ[ℂ]
      (L.homLine (canonicalLine E M)).cohomology q := by
  let _ := scalarModule (DualSheaf E M e L) (coordinateAtlas E M e).object.scalar q
  exact (dualComparison E M e L q)

def groupDualCanonical (q : ℕ) :
    Serre.Group (coordinateAtlas E M e) (DualSheaf E M e (canonicalLine E M)) q ≃ₗ[ℂ]
      holomorphicCohomology E M q := by
  let _ := scalarModule (DualSheaf E M e (canonicalLine E M)) (coordinateAtlas E M e).object.scalar q
  exact (dualCanonical E M e q)

theorem groupDualBound
    {r : ℕ} (hf : HasFrames E M N r) (hk : (canonicalLine E M).IsTrivial)
    (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E M))
    (h : ∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E M),
      ∃ c : ℂ, f = π ≫ scalarEnd _ c) :
    Module.finrank ℂ (Serre.Group (coordinateAtlas E M e) (dualObject E M e N) 0) ≤ 1 := by
  let _ := scalarModule (dualObject E M e N) (coordinateAtlas E M e).object.scalar 0
  exact finrank_dual_bound E M e N hf hk π h

end ComplexGeometry.SerreDuality
