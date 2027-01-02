module

import ComplexGeometry.Manifold.OneForm.Holomorphic.FirstBetti
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic

/-!
# An irregularity bound from a codimension bound on real periods
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X] [T2Space X] [CompactSpace X]
  [FiniteDimensional ℂ (holomorphicOneForms E X)]

/-- If the real periods have codimension at most one, then the
irregularity exceeds the number of holomorphic one-forms by at most one. -/
theorem irregularity_le_oneForms_add_one
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicOneForms E X) + 1 := by
  have h := hb.trans (add_le_add_left (firstBettiNumber_le_irregularity_add_oneForms E X) 1)
  have hn : 2 * finrank ℂ (holomorphicCohomology E X 1) ≤
      finrank ℂ (holomorphicCohomology E X 1) + finrank ℂ (holomorphicOneForms E X) + 1 := by
    exact_mod_cast h
  omega

end ComplexGeometry
