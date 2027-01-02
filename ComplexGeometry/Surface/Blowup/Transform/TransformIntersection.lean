module

import ComplexGeometry.Surface.Blowup.Numerical.Intersection
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Blowup.Transform.TangentDivisor

/-!
# Products of total and strict transforms and the canonical square
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι κ : Type*} (L : LineCocycle E X ι) (K : LineCocycle E X κ)

theorem intersectionNumber_transformLine_exceptional (n : ℕ) :
    (transformLine e a L n).intersectionNumber (finrank_eq_two e) (exceptionalLine e a) = n :=
  (intersectionNumber_exceptional e a _).trans (transformLine_degree e a L n)

theorem intersectionNumber_pullback_transformLine (n : ℕ) :
    (L.pullback (contMDiff_blowdown e a)).intersectionNumber (finrank_eq_two e)
      (transformLine e a K n) = L.intersectionNumber (finrank_eq_two e) K := by
  rw [transformLine,intersectionNumber_homLine_right,intersectionNumber_power_right,
    intersectionNumber_pullback,intersectionNumber_pullback_exceptional,mul_zero,sub_zero]

theorem intersectionNumber_transformLine (m n : ℕ) :
    (transformLine e a L m).intersectionNumber (finrank_eq_two e) (transformLine e a K n) =
      L.intersectionNumber (finrank_eq_two e) K - m * (n : ℤ) := by
  unfold transformLine
  rw [intersectionNumber_homLine_left,intersectionNumber_power_left,
    intersectionNumber_pullback_transformLine,intersectionNumber_comm _ (exceptionalLine e a),
    intersectionNumber_transformLine_exceptional]

theorem intersectionNumber_canonical_transformLine (n : ℕ) :
    (canonicalLine E (PointBlowup e a)).intersectionNumber (finrank_eq_two e)
      (transformLine e a L n) =
      (canonicalLine E X).intersectionNumber (finrank_eq_two e) L + n := by
  rw [← (canonicalIso e a).intersectionNumber_left,intersectionNumber_tensor_left,
    intersectionNumber_pullback_transformLine,intersectionNumber_comm _ (exceptionalLine e a),
    intersectionNumber_transformLine_exceptional]

theorem canonical_square :
    (canonicalLine E (PointBlowup e a)).intersectionNumber (finrank_eq_two e)
      (canonicalLine E (PointBlowup e a)) =
      (canonicalLine E X).intersectionNumber (finrank_eq_two e) (canonicalLine E X) - 1 := by
  rw [← (canonicalIso e a).intersectionNumber_left,intersectionNumber_tensor_left,
    intersectionNumber_comm _ (exceptionalLine e a),intersectionNumber_canonical_exceptional,
    ← (canonicalIso e a).intersectionNumber_right,intersectionNumber_tensor_right,
    intersectionNumber_pullback,intersectionNumber_pullback_exceptional,add_zero,sub_eq_add_neg]

end PointBlowup

end ComplexGeometry
