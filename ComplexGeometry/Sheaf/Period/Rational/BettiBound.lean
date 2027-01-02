module

import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic

/-!
# Positive irregularity from real periods
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X] [T2Space X] [CompactSpace X]

variable (E) in
theorem irregularity_pos_of_firstBettiNumber_pos (hb : 0 < firstBettiNumber X) :
    0 < finrank ℂ (holomorphicCohomology E X 1) := by
  have h := lt_of_lt_of_le hb (firstBetti_le_twice_irregularity E X)
  by_contra! he
  simp [Nat.eq_zero_of_le_zero he] at h

end ComplexGeometry
