module

import ComplexGeometry.Surface.TorusCover.TorusTower
import ComplexGeometry.Manifold.Covering.FiniteCover
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Torus.FirstBetti
public import ComplexGeometry.Torus.Betti

/-!
# First Betti obstructions for compact unramified covers
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [PreconnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {π : Y → X} (hπ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ π)

include hπ

theorem firstBettiNumber_le_of_compact_localDiffeomorph :
    firstBettiNumber X ≤ firstBettiNumber Y := by
  let := ChartedSpace.locallyPathConnectedSpace E Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨hc,hf⟩ := finiteCovering_of_compact_localDiffeomorph hπ
  exact firstBettiNumber_le_of_covering (Classical.choice (inferInstance : Nonempty Y)) hc
    (surjective_of_compact_localDiffeomorph hπ) (hf _)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem not_torus_cover_of_firstBettiNumber_one (d : finrank ℂ E = 2)
    (h₁ : firstBettiNumber X = 1) : ¬ HasTorusCover E Y := by
  intro ht
  have h := (hasTorusCover_iff_of_compact_localDiffeomorph hπ).mp ht
  have hn : ¬ IsComplexTorus E X := fun hX ↦ by
    rw [hX.firstBettiNumber_surface d] at h₁
    norm_num at h₁
  rw [h.firstBettiNumber_of_not_torus d hn] at h₁
  norm_num at h₁

end ComplexGeometry
