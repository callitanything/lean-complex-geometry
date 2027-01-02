module

import ComplexGeometry.Surface.Bielliptic.Presentation.Torus
import ComplexGeometry.Surface.Bielliptic.Presentation.Dimension
import ComplexGeometry.Surface.TorusCover.TorusTower
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Descent of the torus condition in algebraic dimension at most one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X]
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X ≤ 1)

include d ha

/-- The bi-elliptic alternative would force algebraic dimension greater
than one. -/
theorem hasTorusCover_iff_of_algebraicDimension_le_one :
    HasTorusCover E X ↔ IsComplexTorus E X := by
  rw [hasTorusCover_iff_torus_or_bielliptic d]
  exact or_iff_left (fun h ↦ h.one_lt_algebraicDimension.not_ge ha)

theorem isComplexTorus_iff_of_cover_of_algebraicDimension_le_one {Y : Type}
    [TopologicalSpace Y] [ChartedSpace E Y] [ConnectedSpace Y] [CompactSpace Y] [T2Space Y]
    {p : Y → X} (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) :
    IsComplexTorus E Y ↔ IsComplexTorus E X := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_compact_localDiffeomorph hp⟩
  exact (hasTorusCover_iff_of_algebraicDimension_le_one d ha).mp
    ((hasTorusCover_iff_of_compact_localDiffeomorph hp).mp h.hasTorusCover)

end ComplexGeometry
