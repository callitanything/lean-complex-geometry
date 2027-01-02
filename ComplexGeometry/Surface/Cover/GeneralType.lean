module

public import ComplexGeometry.Surface.Classification.GeneralType
import ComplexGeometry.Manifold.Canonical.Ring.RingPullback
import ComplexGeometry.Manifold.Canonical.Growth.TaylorBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod

/-!
# General type on the source of a surjection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {p : Y → X}

/-- The map may have ramification and may contract curves. -/
theorem IsSurfaceOfGeneralType.of_surjective (h : IsSurfaceOfGeneralType E X)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) (hs : Surjective p) :
    IsSurfaceOfGeneralType E Y := by
  refine ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,h.1.dimension⟩,
    le_antisymm ?_ ?_⟩
  · simpa [h.1.dimension] using kodairaDimension_le_finrank E Y
  · exact h.2.symm.le.trans (kodairaDimension_le_of_surjective hp hs)

end ComplexGeometry
