module

public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import Mathlib.Topology.Covering.Basic
import ComplexGeometry.LineBundle.Root.RootCover

/-!
# The unramified cover attached to a root presentation
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

theorem surjective_projection : Surjective D.projection := by
  exact LineCocycle.Root.surjective_base (s := D.frame) (hn := D.positive) (hs := D.nonzero)

theorem card_projection (x : M) :
    Nat.card {r : D.Cover // D.projection r = x} = D.multiplicity := by
  exact LineCocycle.Root.card_fiber (s := D.frame) (hn := D.positive) (hs := D.nonzero) x

theorem isCoveringMap_projection [T2Space M] : IsCoveringMap D.projection := by
  exact LineCocycle.Root.isCoveringMap_base (s := D.frame) (hn := D.positive) (hs := D.nonzero)

theorem isProperMap_projection [T2Space M] : IsProperMap D.projection := by
  exact LineCocycle.Root.isProperMap_base (s := D.frame) (hn := D.positive) (hs := D.nonzero)

theorem isLocalDiffeomorph_projection [IsManifold 𝓘(ℂ, E) ∞ M] :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ D.projection := by
  exact LineCocycle.Root.isLocalDiffeomorph_base (s := D.frame) (hn := D.positive) (hs := D.nonzero)

end RootPresentation

end ComplexGeometry
