module

import ComplexGeometry.Surface.Fibration.Ramification.Intersection
import ComplexGeometry.Surface.Fibration.Intersection.BaseDegree
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Fibration.Ramification.Divisor
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Intersection.Pairing.WeightedTensor
import ComplexGeometry.LineBundle.Picard.TorsionLocalExtension

/-!
# The relative tangent line and its intersection term
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]
  [T2Space X] [CompactSpace B] [ConnectedSpace B] (d : finrank ℂ E = 2)

/-- When the chosen set contains the critical values, the repeated parts
of the fibers correct the determinant of the smooth vertical tangent. -/
abbrev relativeTangentLine :=
  ((canonicalLine E X).homLine ((canonicalLine ℂ B).pullback hp)).tensor
    (verticalRamificationLine hp hs S)

include hs in
theorem intersectionNumber_pullback_curve_eq_zero {ι κ : Type*}
    (A : LineCocycle ℂ B ι) (H : LineCocycle ℂ B κ) :
    (A.pullback hp).intersectionNumber d (H.pullback hp) = 0 := by
  let b := Classical.choice (inferInstance : Nonempty B)
  let D := IsCompactDivisor.of_surjective_fiber hp b hs
  have h := D.degree_fiber_zero hp b d H
  rw [IsCompactDivisor.degree_eq_intersectionNumber, intersectionNumber_comm] at h
  rw [intersectionNumber_pullback_of_degree hp b, h, mul_zero]

theorem relativeTangent_pairing (b : B) :
    let R := verticalRamificationLine hp hs S
    let T := relativeTangentLine hp hs S
    T.intersectionNumber d (T.homLine ((canonicalLine E X).power (-1 : ℤ))) =
      (2 * (curveGenus B : ℤ) - 2) *
      (canonicalLine E X).intersectionNumber d ((line (point b)).pullback hp) +
      (canonicalLine E X).intersectionNumber d R - R.intersectionNumber d R := by
  dsimp only [relativeTangentLine]
  simp only [homLine, intersectionNumber_power_right,
    intersectionNumber_tensor_left, intersectionNumber_tensor_right,
    intersectionNumber_power_left]
  let A := (canonicalLine ℂ B).pullback hp
  let K := canonicalLine E X
  let R := verticalRamificationLine hp hs S
  rw [intersectionNumber_comm d R K, intersectionNumber_comm d R A,
    intersectionNumber_comm d K A, verticalRamification_intersection_pullback hp hs S d,
    intersectionNumber_pullback_curve_eq_zero hp hs d, intersectionNumber_pullback_of_degree hp b,
    degree_canonicalLine, intersectionNumber_comm d ((line (point b)).pullback hp) K]
  ring

end ComplexGeometry
