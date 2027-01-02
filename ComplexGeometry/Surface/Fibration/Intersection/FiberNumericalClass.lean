module

public import ComplexGeometry.Curve.Euler.CurveEulerDegree
public import ComplexGeometry.LineBundle.Euler.LineEulerPullback
public import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.LineBundle.Euler.LineEulerClass
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
import ComplexGeometry.LineBundle.Euler.EulerOperations
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
public import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma

/-!
# Numerical equivalence and arithmetic genus of the full Cartier fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)
  [T2Space X] [CompactSpace X] (d : finrank ℂ E = 2)

open CurveDivisor

namespace LineCocycle

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] in
theorem eulerClass_pullback_of_degree (A : LineCocycle ℂ B κ) :
    (A.pullback hp).eulerClass = A.degree • ((line (point b)).pullback hp).eulerClass := by
  let P := line (point b)
  have he : (P.power A.degree).degree = A.degree := by
    rw [degree_power,(isPointSection b).degree_eq_one,mul_one]
  have hz := ((A.homLine (P.power A.degree)).eulerClass_eq_zero_iff_degree_eq_zero).mpr
    (by rw [degree_homLine,he,sub_self])
  rw [eulerClass_homLine,eulerClass_power,sub_eq_zero] at hz
  rw [eulerClass_pullback,eulerClass_pullback,← hz,map_zsmul]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] in
theorem eulerClass_fiber_eq (c : B) :
    ((line (point b)).pullback hp).eulerClass =
      ((line (point c)).pullback hp).eulerClass := by
  rw [eulerClass_pullback_of_degree hp c,(isPointSection b).degree_eq_one,one_zsmul]

namespace IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))

theorem degree_fiber_eq (c : B) (H : IsCompactDivisor (fiberDivisorSection hp c))
    (K : LineCocycle E X ι) : D.degree d K = H.degree d K := by
  rw [degree_eq_intersectionNumber,degree_eq_intersectionNumber,intersectionNumber,
    intersectionNumber,eulerClass_fiber_eq hp b c]

omit [CompactSpace B] [ConnectedSpace B] in
theorem arithmeticGenus_eq_degree (D : IsCompactDivisor s) :
    2 * arithmeticGenus s - 2 = D.degree d (canonicalLine E X) + D.degree d L := by
  rw [arithmeticGenus_adjunction d D.dense,degree_eq_intersectionNumber,
    degree_eq_intersectionNumber]

omit [CompactSpace B] [ConnectedSpace B] in
include D in
omit [T2Space B] in
theorem fiber_arithmeticGenus :
    2 * arithmeticGenus (fiberDivisorSection hp b) - 2 = D.degree d (canonicalLine E X) := by
  rw [D.arithmeticGenus_eq_degree d,D.fiber_self_intersection hp b d,add_zero]

include D d in
theorem fiber_arithmeticGenus_eq (c : B) (H : IsCompactDivisor (fiberDivisorSection hp c)) :
    arithmeticGenus (fiberDivisorSection hp b) = arithmeticGenus (fiberDivisorSection hp c) := by
  have h := D.fiber_arithmeticGenus hp b d
  rw [D.degree_fiber_eq hp b d c H,← H.fiber_arithmeticGenus hp c d] at h
  omega

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
