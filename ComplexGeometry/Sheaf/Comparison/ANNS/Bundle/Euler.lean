module

import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Dolbeault
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
public import ANNS.ChapterIII.DolbeaultCohomology
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation

/-!
# Euler characteristic through Dolbeault cohomology
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold BigOperators
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Module
open HolBundle.Presentation

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)

/-- The Euler characteristic is the alternating sum of the Dolbeault dimensions. -/
theorem moduleEulerChar_eq_dolbeault :
    moduleEulerChar N = ∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ q *
      finrank ℂ (Dolbeault.Dol (framedBundle E M e N hf).data 0 q) := by
  have hd : Module.finrank ℂ E = n := e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ)
  rw [moduleEulerChar_eq_sum (n := n + 1) (fun q hq ↦
    subsingleton_cohomology E M N hf (by omega))]
  apply Finset.sum_congr rfl
  intro q _
  rw [(dolbeaultEquiv E M e N hf q).finrank_eq]

end ComplexGeometry.ANNSComparison
