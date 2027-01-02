module

import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees
import ComplexGeometry.Surface.Exceptional.ExceptionalIntersection
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves

/-!
# The curve test for the canonical line excludes exceptional curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}

omit [ConnectedSpace M] in
theorem isMinimalSurface_of_canonical_isNefOnCurves
    (h : (canonicalLine E M).IsNefOnCurves d) :
    IsMinimalSurface E M := by
  refine ⟨inferInstance, d, ?_⟩
  intro i C
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod, d])
  have hs := (C.toIsEmbeddedRationalCurve.isSmoothHypersurface d).isDefiningSection
  have hn := h.intersection_nonneg hs.dense_ne_zero
  rw [intersectionNumber_eq_degreeOnCurve d _ C.holomorphic C.embedding C.immersion hs,
    C.canonical_degree d] at hn
  omega

theorem isMinimalSurface_iff_canonical_isNefOnCurves (d : finrank ℂ E = 2)
    (hk : kodairaDimension E M ≠ ⊥) :
    IsMinimalSurface E M ↔ (canonicalLine E M).IsNefOnCurves d :=
  ⟨fun hm ↦ hm.canonical_isNefOnCurves hk, isMinimalSurface_of_canonical_isNefOnCurves⟩

end ComplexGeometry
