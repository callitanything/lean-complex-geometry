module

public import ComplexGeometry.Curve.Degree.CurveChernPeriod
public import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Surface.Intersection.Pairing.IntersectionDivisor

/-!
# Adjunction and vanishing intersections on complex surfaces
-/

public section

open Function Set TauCeti Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [ParacompactSpace M]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {i : B → M}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsEmbedding i)
  (hd : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x))
  (C : IsSmoothHypersurface ℂ E (range i))

namespace IsSmoothHypersurface

variable {S : Set M} (D : IsSmoothHypersurface ℂ E S)

theorem intersectionWith_eq_chernPeriods :
    D.intersectionWith hi e = (D.line e).chernPeriods (curveClass hi) :=
  ((D.line e).chernPeriods_curveClass hi).symm

include D hi e in
theorem disjoint_of_bettiNumber_eq_zero (hn : ¬ range i ⊆ S) (h : bettiNumber M 2 = 0) :
    Disjoint S (range i) :=
  (D.intersectionWith_eq_zero_iff e hi hn).mp
    ((D.line e).degreeOnCurve_eq_zero_of_bettiNumber_eq_zero hi h)

theorem selfIntersection_eq_zero_of_bettiNumber_eq_zero (h : bettiNumber M 2 = 0) :
    C.selfIntersection hi e he = 0 :=
  (C.line e).degreeOnCurve_eq_zero_of_bettiNumber_eq_zero hi h

include hd

omit [ParacompactSpace M] [T2Space M] in
theorem adjunction_genus :
    (canonicalLine E M).degreeOnCurve hi + C.selfIntersection hi e he =
      2 * (curveGenus B : ℤ) - 2 :=
  (C.adjunction_degree hi e he hd).trans (LineCocycle.degree_canonicalLine B)

theorem selfIntersection_eq_of_rationalFirstChern_eq_zero
    (hk : (canonicalLine E M).rationalFirstChern = 0) :
    C.selfIntersection hi e he = 2 * (curveGenus B : ℤ) - 2 := by
  simpa only [(canonicalLine E M).degreeOnCurve_eq_zero_of_rationalFirstChern_eq_zero hi hk,
    zero_add] using C.adjunction_genus hi e he hd

include C e he hi in
theorem curveGenus_eq_one_of_bettiNumber_eq_zero (h : bettiNumber M 2 = 0) :
    curveGenus B = 1 := by
  have ha := C.adjunction_genus hi e he hd
  rw [(canonicalLine E M).degreeOnCurve_eq_zero_of_bettiNumber_eq_zero hi h,
    C.selfIntersection_eq_zero_of_bettiNumber_eq_zero hi e he h] at ha
  omega

end IsSmoothHypersurface

end ComplexGeometry
