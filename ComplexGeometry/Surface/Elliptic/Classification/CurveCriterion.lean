module

import ComplexGeometry.Surface.Fibration.Intersection.BaseDegree
import ComplexGeometry.Surface.Elliptic.Classification.CanonicalTest
import ComplexGeometry.Surface.AlgebraicDimension.One.Fibration
import ComplexGeometry.Surface.Classification.ClassDimensions
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
import ComplexGeometry.Surface.Elliptic.Canonical.PowerPullback
import ComplexGeometry.Surface.MinimalModel.CanonicalTest

/-!
# The canonical curve test on all compact elliptic surfaces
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

theorem IsEllipticSurface.canonical_intersection_zero_of_le_one
    (f : IsEllipticSurface E M) (ha : algebraicDimension E M ≤ 1) (hm : IsMinimalSurface E M)
    {S : Set M} (C : IsAnalyticHypersurface E S) :
    (canonicalLine E M).intersectionNumber hm.dimension C.reducedLine = 0 := by
  obtain ⟨B,_,_,_,_,_,_,_,p,hp⟩ := f.2
  obtain ⟨n,ι,A,hn,⟨e⟩⟩ := hp.exists_canonical_power_pullback (hm.isRelativelyMinimal p)
  have h := intersectionNumber_pullback_zero_of_algebraicDimension_le_one
    hp.holomorphic hp.surjective hm.dimension ha A C
  rw [e.intersectionNumber_left, intersectionNumber_power_left] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem IsMinimalSurface.canonical_intersection_zero_of_algebraicDimension_one
    (hm : IsMinimalSurface E M) (ha : algebraicDimension E M = 1)
    {S : Set M} (C : IsAnalyticHypersurface E S) :
    (canonicalLine E M).intersectionNumber hm.dimension C.reducedLine = 0 :=
  (isEllipticSurface_of_algebraicDimension_one hm.dimension ha).canonical_intersection_zero_of_le_one
    ha.le hm C

/-- In algebraic dimension one even a negative degree on the base
can have zero intersection with every curve on the surface. -/
theorem IsEllipticSurface.canonical_curve_test (f : IsEllipticSurface E M) :
    (canonicalLine E M).IsNefOnCurves f.1.dimension ↔
      IsMinimalSurface E M ∧ (algebraicDimension E M ≤ 1 ∨ kodairaDimension E M ≠ ⊥) := by
  rcases f.1.algebraicDimension_cases with ha | ha | ha
  · exact (f.algebraicDimension_pos.ne' ha).elim
  · refine ⟨fun h ↦ ⟨isMinimalSurface_of_canonical_isNefOnCurves h, Or.inl ha.le⟩,?_⟩
    exact fun ⟨hm,_⟩ _ C _ ↦ (hm.canonical_intersection_zero_of_algebraicDimension_one ha C).ge
  rw [f.canonical_isNefOnCurves_iff ha, ha]
  simp

end ComplexGeometry
