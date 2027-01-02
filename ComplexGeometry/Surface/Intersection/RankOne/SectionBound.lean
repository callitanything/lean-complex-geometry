module

import ComplexGeometry.Surface.Intersection.RankOne.Generator
import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Intersection.Adjoint.Sections
import ComplexGeometry.Surface.Intersection.NegativePower
import ComplexGeometry.Surface.Intersection.RankOne.PositiveSquare
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Lower bounds for sections in each nonnegative degree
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
variable {d : finrank ℂ E = 2}
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}

omit [ConnectedSpace M] in
theorem intersectionNumber_eq_product_of_square_one
    (hu : H.intersectionNumber d H = 1)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    {κ : Type*} (L : LineCocycle E M ι) (A : LineCocycle E M κ) :
    L.intersectionNumber d A =
      H.intersectionNumber d L * H.intersectionNumber d A := by
  apply mul_left_cancel₀ h.1.ne'
  rw [rank_one_pairing_of_centered h.2.2,
    intersectionNumber_eq_mul_of_square_one hu h L,intersectionNumber_eq_mul_of_square_one hu h A,
    canonicalSquare_eq_square_of_rank_one hu h]
  ring

theorem section_bound_of_rank_one_or_excess
    (ha : algebraicDimension E M = 2) (hq : finrank ℂ (holomorphicCohomology E M 1) = 0)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hu : H.intersectionNumber d H = 1) (hk : (canonicalLine E M).intersectionNumber d H < 0)
    (hl : 0 ≤ H.intersectionNumber d L) :
    2 + H.intersectionNumber d L *
        (H.intersectionNumber d L - (canonicalLine E M).intersectionNumber d H) ≤
      2 * (finrank ℂ L.sections : ℤ) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  refine or_iff_not_imp_right.mpr fun he ↦ ?_
  have hp : H.IsNefOnCurves d :=
    fun _ C hc ↦ (positive_on_curves_of_square_one hu h hk C hc).le
  have hz : finrank ℂ (L.cohomology 2) = 0 := by
    by_contra hn
    apply he
    apply exists_centered_second_excess (L := L)
    rw [hp.finrank_hom_canonical_zero_of_nonneg hk hl]
    exact Nat.pos_of_ne_zero hn
  have hr := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha L
  rw [hq,hz,intersectionNumber_eq_product_of_square_one hu h,
    intersectionNumber_eq_mul_of_square_one hu h] at hr
  simp only [Nat.cast_zero] at hr
  linarith only [hr,Int.natCast_nonneg (finrank ℂ (L.cohomology 1)),
    Int.natCast_nonneg (finrank ℂ (holomorphicCohomology E M 2))]

end ComplexGeometry
