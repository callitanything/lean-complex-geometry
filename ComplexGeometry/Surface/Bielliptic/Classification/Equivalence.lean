module

import ComplexGeometry.Surface.Inoue.Map.Equivalence
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Surface.EllipticBundle.Tower

/-!
# Invariance of bi-ellipticity under biholomorphisms
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ Y]

omit [FiniteDimensional ℂ E] in
theorem IsBiellipticSurface.of_diffeomorph (h : IsBiellipticSurface E X)
    (e : X ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ Y) : IsBiellipticSurface E Y := by
  let := h.1.manifold
  let := h.1.hausdorff
  let := h.1.compact
  let := h.1.connected
  have hY := h.1.of_diffeomorph e
  let := hY.manifold
  let := hY.hausdorff
  let := hY.compact
  let := hY.connected
  refine ⟨hY, ?_, h.2.2.of_compact_localDiffeomorph h.1.dimension e.symm.isLocalDiffeomorph⟩
  rw [firstBettiNumber_eq_of_homeomorph _ ⟨e.toHomeomorph.symm⟩]
  exact h.2.1

end ComplexGeometry
