module

public import ComplexGeometryHRR.DolbeaultDifferential
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Index
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Euler
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation

@[expose] public section

open scoped ContDiff Manifold
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FrechetOperator
open ComplexGeometry.DolCoordinates ANNS.ChapterIII.ComplexGeometry
open TopologicalSpace IsManifold CategoryTheory

namespace IndexInterop

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
variable {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)
variable (g : Fundamental.Metric (pure E X e))
variable (h : (framedBundle E X e N hf).data.Metric)

/-- Sheaf Euler characteristic as the index of a differential operator
in the target library. No ellipticity theorem is used here. -/
theorem operator_sheaf_index :
    letI := DolbeaultRealAtlas.charted (pure E X e)
    (differential (pure E X e) (framedBundle E X e N hf).data g h 0
      (euclideanModelEquiv (n := n) (r := r) 0 (fun i : Fin (n+1) ↦ evenDegree i))
      (euclideanModelEquiv (n := n) (r := r) 0 (fun i : Fin (n+1) ↦ evenDegree i + 1))
    ).toLinearMap.index = moduleEulerChar N := by
  let := DolbeaultRealAtlas.charted (pure E X e)
  exact (model_index (pure E X e) (framedBundle E X e N hf).data g h 0).trans
    (moduleEulerChar_eq_dolbeault E X e N hf).symm


end IndexInterop
