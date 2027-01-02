module

import ComplexGeometry.Surface.Classification.CanonicalComponent
import ComplexGeometry.Surface.TorusCover.TorusTower
public import ComplexGeometry.Manifold.Canonical.Cover.RootComponent
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Manifold.Canonical.Cover.ComponentVolume

/-!
# Tori over quotients with a torus cover
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry.CanonicalRoot

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {n : ℕ} {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

theorem torus_component (h : HasTorusCover E M) (hE : finrank ℂ E = 2) :
    IsComplexTorus E (component a) := by
  let := h.compactSpace
  let := h.connectedSpace
  have hc : HasTorusCover E (component a) :=
    (hasTorusCover_iff_of_compact_localDiffeomorph (isLocalDiffeomorph_componentBase a)).mpr h
  exact (hc.isComplexTorus_iff hE).mpr (canonicalOrder_component a)

end ComplexGeometry.CanonicalRoot
