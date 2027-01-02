module

import ComplexGeometry.Surface.Intersection.RankOne.Generator
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
import ComplexGeometry.Surface.Intersection.RankOne.Structure

/-!
# An odd canonical coefficient on a surface with numerical rank one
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

theorem odd_canonical_degree_of_square_one (ha : algebraicDimension E M = 2)
    {ι : Type*} {H : LineCocycle E M ι} (hs : H.intersectionNumber d H = 1) :
    Odd (-(canonicalLine E M).intersectionNumber d H) := by
  have he := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha H
  rw [hs] at he
  refine ⟨(finrank ℂ H.sections : ℤ) - finrank ℂ (H.cohomology 1) +
        finrank ℂ (H.cohomology 2) -
      (1 - finrank ℂ (holomorphicCohomology E M 1) + finrank ℂ (holomorphicCohomology E M 2))
      - 1,?_⟩
  omega

theorem rank_one_generator_or_excess (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    (bettiNumber M 2 = 1 ∧ Subsingleton (holomorphicCohomology E M 2) ∧
      ∃ (H : LineCocycle E M M) (r : ℤ), 0 < r ∧ Odd r ∧ H.intersectionNumber d H = 1 ∧
        (canonicalLine E M).intersectionNumber d H = -r ∧ canonicalSquare M d = r^2 ∧
        (∀ A : LineCocycle E M M, (canonicalLine E M).intersectionNumber d A =
          -r * H.intersectionNumber d A) ∧
        ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
          IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases subsingleton_holomorphic_two_or_excess_of_rank_one h with h₂ | he
  · obtain ⟨hb,H,hs,hn⟩ := exists_square_one_negative_of_rank_one h h₂
    refine Or.inl ⟨hb,h₂,H,-(canonicalLine E M).intersectionNumber d H,neg_pos.mpr hn,
      odd_canonical_degree_of_square_one ha hs,hs,(neg_neg _).symm,?_,?_,?_⟩
    · rw [neg_sq]
      exact canonicalSquare_eq_square_of_rank_one hs h
    · intro A
      rw [neg_neg]
      exact intersectionNumber_eq_mul_of_square_one hs h A
    · exact fun _ C hc ↦ positive_on_curves_of_square_one hs h hn C hc
  exact Or.inr he

end ComplexGeometry
