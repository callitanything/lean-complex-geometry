module

import ComplexGeometry.Surface.Elliptic.BlowdownPullback
import ComplexGeometry.Surface.Classification.CanonicalPencil
import ComplexGeometry.Surface.MinimalModel.Existence
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.MinimalModel.Basic
import ComplexGeometry.Surface.MinimalModel.Invariants

/-!
# Proper ellipticity on an arbitrary compact complex surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem IsCompactComplexSurface.isProperlyEllipticSurface_of_kodairaDimension_one
    (h : IsCompactComplexSurface E M) (hk : kodairaDimension E M = 1) :
    IsProperlyEllipticSurface E M := by
  have := h.connected
  have := h.compact
  have := h.hausdorff
  obtain ⟨P⟩ := nonempty_minimalModel (X := M) h.dimension
  have hP := P.minimal.isProperlyEllipticSurface_of_kodairaDimension_one
    (P.kodairaDimension_eq.symm.trans hk)
  obtain ⟨B,t,c,a,hT,hK,hC,hN,p,hp⟩ := hP.1.2
  exact ⟨⟨h, B, t, c, a, hT, hK, hC, hN, p ∘ P.projection, hp.comp_blowdownSequence P.sequence⟩, hk⟩

/-- Proper ellipticity can be tested on any minimal model. -/
theorem isProperlyEllipticSurface_iff :
    IsProperlyEllipticSurface E M ↔ IsCompactComplexSurface E M ∧ kodairaDimension E M = 1 :=
  ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ h.1.isProperlyEllipticSurface_of_kodairaDimension_one h.2⟩

variable [CompactSpace M] [T2Space M] [ConnectedSpace M]

theorem MinimalModel.isProperlyEllipticSurface_iff (P : MinimalModel E M) :
    IsProperlyEllipticSurface E P.Space ↔ IsProperlyEllipticSurface E M := by
  rw [P.minimal.isProperlyEllipticSurface_iff, ← P.kodairaDimension_eq,
    _root_.ComplexGeometry.isProperlyEllipticSurface_iff]
  exact (and_iff_right ⟨inferInstance,inferInstance,inferInstance,inferInstance,P.finrank⟩).symm

end ComplexGeometry
