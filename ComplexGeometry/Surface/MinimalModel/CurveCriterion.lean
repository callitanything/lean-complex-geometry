module

import ComplexGeometry.Surface.Elliptic.Classification.CurveCriterion
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalDegree
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees
import ComplexGeometry.Surface.MinimalModel.CanonicalTest
import ComplexGeometry.LineBundle.Growth.Characterization

/-!
# The canonical curve test outside algebraic dimension two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]

theorem IsMinimalSurface.canonical_isNefOnCurves_of_algebraicDimension_le_one
    (hm : IsMinimalSurface E M) (ha : algebraicDimension E M ≤ 1) :
    (canonicalLine E M).IsNefOnCurves hm.dimension := by
  rcases ha.lt_or_eq with hz | hz
  · intro S C hc
    exact hm.canonical_nonneg_of_irreducible (Cardinal.lt_one_iff.mp hz)
      C.isReduced_reducedSection hc
  intro S C _
  exact (hm.canonical_intersection_zero_of_algebraicDimension_one hz C).ge

theorem isMinimalSurface_iff_of_algebraicDimension_le_one (d : finrank ℂ E = 2)
    (ha : algebraicDimension E M ≤ 1) :
    IsMinimalSurface E M ↔ (canonicalLine E M).IsNefOnCurves d :=
  ⟨fun hm ↦ hm.canonical_isNefOnCurves_of_algebraicDimension_le_one ha,
    isMinimalSurface_of_canonical_isNefOnCurves⟩

/-- Failure of the canonical test on a minimal surface forces both
dimensions, independently of the classification of ruled surfaces. -/
theorem IsMinimalSurface.dimensions_of_not_canonical_nef (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves hm.dimension) :
    algebraicDimension E M = 2 ∧ kodairaDimension E M = ⊥ := by
  refine ⟨?_, Classical.byContradiction fun hk ↦ hn (hm.canonical_isNefOnCurves hk)⟩
  have hX : IsCompactComplexSurface E M :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,hm.dimension⟩
  rcases hX.algebraicDimension_cases with ha | ha | ha
  · exact (hn (hm.canonical_isNefOnCurves_of_algebraicDimension_le_one (by simp [ha]))).elim
  · exact (hn (hm.canonical_isNefOnCurves_of_algebraicDimension_le_one ha.le)).elim
  exact ha

theorem IsMinimalSurface.dimensions_of_negative_canonical (hm : IsMinimalSurface E M)
    {ι : Type*} {L : LineCocycle E M ι} {s : L.sections} (hs : s ≠ 0)
    (hn : (canonicalLine E M).intersectionNumber hm.dimension L < 0) :
    algebraicDimension E M = 2 ∧ kodairaDimension E M = ⊥ :=
  hm.dimensions_of_not_canonical_nef (fun h ↦ hn.not_ge (h.intersection_nonneg (dense_nonzero hs)))

end ComplexGeometry
