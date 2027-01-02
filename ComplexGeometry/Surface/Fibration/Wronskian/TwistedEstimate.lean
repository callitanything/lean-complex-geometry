module

import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Intersection.MemberEstimate
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Adding an isotropic line to an integral canonical power
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  {ι : Type*} {A : LineCocycle E M ι} (hz : canonicalSquare M d = 0)

include hz

theorem finrank_canonical_twist_lower (ha : algebraicDimension E M = 2)
    (hA : A.intersectionNumber d A = 0) (m : ℤ) :
    let L := A.tensor ((canonicalLine E M).power m)
    (2 * m - 1) * (canonicalLine E M).intersectionNumber d A +
      2 * (1 - (finrank ℂ (holomorphicCohomology E M 1) : ℤ)) ≤
      2 * ((finrank ℂ L.sections : ℤ) + finrank ℂ (L.cohomology 2)) := by
  let L := A.tensor ((canonicalLine E M).power m)
  have he := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha L
  have heq : L.intersectionNumber d L - (canonicalLine E M).intersectionNumber d L =
      (2 * m - 1) * (canonicalLine E M).intersectionNumber d A := by
    unfold L
    simp only [intersectionNumber_tensor_left,intersectionNumber_power_left,
      intersectionNumber_tensor_right,intersectionNumber_power_right,hA,
      intersectionNumber_comm d A (canonicalLine E M),
      show (canonicalLine E M).intersectionNumber d (canonicalLine E M) = 0 from hz]
    ring
  rw [heq] at he
  dsimp only
  linarith only [he,Int.natCast_nonneg (finrank ℂ (L.cohomology 1)),
    Int.natCast_nonneg (finrank ℂ (holomorphicCohomology E M 2))]

theorem finrank_dual_canonical_twist_eq_zero
    (h : (canonicalLine E M).IsNefOnCurves d)
    (ha : 0 < (canonicalLine E M).intersectionNumber d A) (m : ℤ) :
    finrank ℂ ((A.tensor ((canonicalLine E M).power m)).homLine (canonicalLine E M)).sections =
      0 := by
  apply h.finrank_zero_of_neg
  rw [intersectionNumber_homLine_right,intersectionNumber_tensor_right,
    intersectionNumber_power_right,
    show (canonicalLine E M).intersectionNumber d (canonicalLine E M) = 0 from hz,mul_zero]
  omega

end ComplexGeometry.LineCocycle
