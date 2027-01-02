module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneForms
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import ComplexGeometry.LineBundle.Meromorphic.AlgebraicDimensionZero

/-!
# Bounds for the holomorphic Euler characteristic from cohomology dimensions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [CompactSpace X]

theorem structureEulerChar_bounds_of_algebraicDimension_zero
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i))
    (ht : finrank ℂ (holomorphicCohomology E X 2) ≤ finrank ℂ (canonicalLine E X).sections)
    (hr : finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicOneForms E X) + 1) :
    -2 ≤ structureEulerChar E X ∧ structureEulerChar E X ≤ 2 := by
  have hg := (canonicalLine E X).finrank_sections_le_one_of_algebraicDimension_zero ha
  have h := finrank_holomorphicOneForms_le_two ha d
  rw [structureEulerChar_three_terms hv]
  omega

/-- Separate the three possible discrepancies. The two dimension
comparisons are needed in only one direction for this step. -/
theorem cohomology_obstruction_of_large_structureEulerChar
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (he : 3 ≤ |structureEulerChar E X|) :
    (∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E X i)) ∨
    finrank ℂ (canonicalLine E X).sections < finrank ℂ (holomorphicCohomology E X 2) ∨
    finrank ℂ (holomorphicOneForms E X) + 1 < finrank ℂ (holomorphicCohomology E X 1) := by
  by_contra! h
  obtain ⟨hv,ht,hr⟩ := h
  obtain ⟨hl,hu⟩ := structureEulerChar_bounds_of_algebraicDimension_zero d ha hv ht hr
  rw [le_abs] at he
  omega

end ComplexGeometry
