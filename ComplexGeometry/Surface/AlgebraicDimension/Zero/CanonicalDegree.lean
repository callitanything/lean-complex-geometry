module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.Intersection
import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Canonical degrees of effective divisors in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)

namespace IsMinimalSurface

include ha

/-- A negative canonical degree would make the reduced curve exceptional. -/
theorem canonical_nonneg_of_irreducible {S : Set X} (hr : L.IsReducedSection s S)
    (hc : IsIrreducibleAnalyticSubset E S) :
    0 ≤ (canonicalLine E X).intersectionNumber hm.dimension L := by
  have hs : s ≠ 0 := by
    obtain ⟨x,hx⟩ := hr.dense_nonzero.nonempty
    exact fun h ↦ hx (congrFun (congrArg Subtype.val h) x)
  rcases selfIntersection_neg_or_numerically_trivial hm.dimension ha hs with h|h
  · by_contra! hk
    obtain ⟨i,hi,_⟩ := hr.exists_exceptional_of_neg hm.dimension hc h hk
    exact hm.no_exceptional i hi
  · exact (h (canonicalLine E X)).ge

/-- The canonical class pairs nonnegatively with all effective divisors,
including nonreduced and reducible ones. -/
theorem canonical_nonneg_of_algebraicDimension_zero (hs : s ≠ 0) :
    0 ≤ (canonicalLine E X).intersectionNumber hm.dimension L := by
  have D := IsCompactDivisor.of_dense (dense_nonzero hs)
  let := D.finite.fintype
  rw [← D.degree_eq_intersectionNumber,D.degree_eq_sum_component]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (Int.natCast_nonneg _)
  rw [IsCompactDivisor.degree_eq_intersectionNumber]
  exact hm.canonical_nonneg_of_irreducible ha
    (D.component i).isReduced_reducedSection i.property.1.1

end IsMinimalSurface

end ComplexGeometry
