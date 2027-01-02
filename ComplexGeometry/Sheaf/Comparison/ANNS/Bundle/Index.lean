module

public import ComplexGeometry.Analysis.FrechetHodge.Dolbeault
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Euler
import ComplexGeometry.Manifold.Hermitian.ModelCoordinates
import ANNS.ChapterIII.SerreMetricExistence
import ANNS.ChapterIII.SmoothMetricExists
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation

/-!
# The Dolbeault operator index and module Euler characteristic

For a holomorphic module with local frames of fixed finite rank on a compact
Hausdorff complex manifold, the index is that of the actual even-to-odd Dolbeault
operator. The model may lie in any universe. The manifold lies in `Type` for sheaf
cohomology. Coordinates and the two Hermitian metrics are chosen internally.
-/

public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory
open ComplexGeometry.FrechetOperator

namespace ComplexGeometry.ANNSComparison

section Coordinates

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)
variable (g : Fundamental.Metric (pure E M e))
variable (h : (framedBundle E M e N hf).data.Metric)

/-- The index of the actual even-to-odd Dolbeault operator equals module Euler characteristic. -/
private theorem dolbeault_index_eq_eulerChar :
    (operator (DolIndex.complex g h 0)).index = moduleEulerChar N := by
  rw [DolIndex.index_eq_sum, moduleEulerChar_eq_dolbeault E M e N hf]

end Coordinates
end ComplexGeometry.ANNSComparison

namespace ComplexGeometry

open ANNSComparison HolomorphicModule

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
  {r : ℕ} (hf : HasLocalFrames N r)

private def indexBaseMetric : Fundamental.Metric (pure E M (modelCoordinates E)) :=
  Tangent.Hermitian.choose (pure E M (modelCoordinates E))

private def indexBundleMetric : (framedBundle E M (modelCoordinates E) N hf).data.Metric :=
  (framedBundle E M (modelCoordinates E) N hf).data.metric_exists.some

/-- The index of the even-to-odd Dolbeault operator for a locally free module on a
compact Hausdorff complex manifold. Coordinates and the two Hermitian metrics are
chosen internally. -/
def dolbeaultOperatorIndex : ℤ :=
  (operator (DolIndex.complex (indexBaseMetric E M) (indexBundleMetric E M N hf) 0)).index

/-- The Dolbeault operator index is the Euler characteristic of the module. -/
theorem dolbeaultOperatorIndex_eq_eulerChar : dolbeaultOperatorIndex E M N hf = moduleEulerChar N := by
  unfold dolbeaultOperatorIndex
  exact dolbeault_index_eq_eulerChar E M (modelCoordinates E) N hf (indexBaseMetric E M)
    (indexBundleMetric E M N hf)

/-- The index agrees with the actual operator in any coordinates and for any
Hermitian metrics on the base and bundle. -/
theorem dolbeaultOperatorIndex_eq_operator {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    (g : Fundamental.Metric (pure E M e)) (h : (framedBundle E M e N hf).data.Metric) :
    dolbeaultOperatorIndex E M N hf = (operator (DolIndex.complex g h 0)).index := by
  rw [dolbeaultOperatorIndex_eq_eulerChar, dolbeault_index_eq_eulerChar E M e N hf g h]

/-- Isomorphic locally free modules have the same operator index, even when the
chosen local frames have different ranks. -/
theorem dolbeaultOperatorIndex_eq_of_iso
    (N' : SheafOfModules.{0} (holomorphicStructureSheaf E M)) {r' : ℕ}
    (hf' : HasLocalFrames N' r') (hi : Nonempty (N ≅ N')) :
    dolbeaultOperatorIndex E M N hf = dolbeaultOperatorIndex E M N' hf' := by
  obtain ⟨i⟩ := hi
  rw [dolbeaultOperatorIndex_eq_eulerChar, dolbeaultOperatorIndex_eq_eulerChar]
  exact moduleEulerChar_eq_of_iso i


end ComplexGeometry
