module

public import ComplexGeometry.Analysis.FrechetHodge.Dolbeault
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Euler

/-!
# The Dolbeault operator index and module Euler characteristic
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory
open ComplexGeometry.FrechetOperator

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)
variable (g : Fundamental.Metric (pure E M e))
variable (h : (framedBundle E M e N hf).data.Metric)

/-- The index of the actual even-to-odd Dolbeault operator equals module Euler characteristic. -/
theorem dolbeault_index_eq_eulerChar :
    (operator (DolIndex.complex g h 0)).index = moduleEulerChar N := by
  rw [DolIndex.index_eq_sum, moduleEulerChar_eq_dolbeault E M e N hf]

end ComplexGeometry.ANNSComparison
