module

import ComplexGeometry.Surface.MinimalModel.Sequence.Cohomology
public import ComplexGeometry.Surface.MinimalModel.Basic
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler

/-!
# Cohomology and Euler characteristic along a minimal-model projection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {n : ℕ} {p : X → Y} {ι : Type*}

namespace IsBlowdownSequence

variable (h : IsBlowdownSequence E n p)

theorem finrank_cohomology_eq (L : LineCocycle E Y ι) (q : ℕ) :
    finrank ℂ ((L.pullback h.holomorphic).cohomology q) = finrank ℂ (L.cohomology q) := by
  obtain ⟨e,_⟩ := h.exists_cohomologyEquiv L
  exact (e q).finrank_eq.symm

theorem holomorphicEulerChar_eq (L : LineCocycle E Y ι) :
    (L.pullback h.holomorphic).holomorphicEulerChar = L.holomorphicEulerChar := by
  rw [LineCocycle.holomorphicEulerChar_def,LineCocycle.holomorphicEulerChar_def]
  congr 1
  funext q
  rw [h.finrank_cohomology_eq]

include h in
theorem finrank_holomorphicCohomology_eq (q : ℕ) :
    finrank ℂ (holomorphicCohomology E X q) = finrank ℂ (holomorphicCohomology E Y q) := by
  refine (moduleCohomologyEquiv q (trivialModuleIso E X)).finrank_eq.symm.trans ?_
  exact (h.finrank_cohomology_eq (trivial E Y) q).trans
    (moduleCohomologyEquiv q (trivialModuleIso E Y)).finrank_eq

include h in
theorem structureEulerChar_eq : structureEulerChar E X = structureEulerChar E Y :=
  h.holomorphicEulerChar_eq (trivial E Y)

end IsBlowdownSequence

namespace MinimalModel

variable (M : MinimalModel E X)

theorem finrank_holomorphicCohomology_eq (q : ℕ) :
    finrank ℂ (holomorphicCohomology E X q) = finrank ℂ (holomorphicCohomology E M.Space q) :=
  M.sequence.finrank_holomorphicCohomology_eq q

theorem structureEulerChar_eq : structureEulerChar E X = structureEulerChar E M.Space :=
  M.sequence.structureEulerChar_eq

end MinimalModel

end ComplexGeometry
