module

import ComplexGeometry.Surface.Intersection.RankOne.Homology
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Intersection.RankOne.PositiveSquare

/-!
# A generator of positive degree on every irreducible curve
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
variable {ι : Type*} {H : LineCocycle E M ι} (hs : H.intersectionNumber d H = 1)

omit [ConnectedSpace M] in
include hs in
theorem canonicalSquare_eq_square_of_rank_one (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    canonicalSquare M d = (canonicalLine E M).intersectionNumber d H ^ 2 := by
  have ht := rank_one_pairing_of_centered h.2.2 H H
  rwa [hs,mul_one,← sq] at ht

omit [ConnectedSpace M] in
include hs in
theorem intersectionNumber_eq_mul_of_square_one (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    {ν : Type*} (A : LineCocycle E M ν) :
    (canonicalLine E M).intersectionNumber d A =
      (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d A := by
  have he := canonicalSquare_eq_square_of_rank_one hs h
  have hn : (canonicalLine E M).intersectionNumber d H ≠ 0 := by
    intro hz
    exact h.1.ne' (by rw [he,hz]; simp)
  apply mul_left_cancel₀ hn
  rw [← mul_assoc,← sq,← he,rank_one_pairing_of_centered h.2.2]

omit [ConnectedSpace M] in
include hs in
theorem positive_on_curves_of_square_one (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hn : (canonicalLine E M).intersectionNumber d H < 0)
    {S : Set M} (C : IsAnalyticHypersurface E S) (hc : IsIrreducibleAnalyticSubset E S) :
    0 < H.intersectionNumber d C.reducedLine := by
  have ht := h.2.1 C hc
  rw [intersectionNumber_eq_mul_of_square_one hs h] at ht
  exact pos_of_mul_neg_right ht hn.le

theorem exists_square_one_negative_of_rank_one (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (h₂ : Subsingleton (holomorphicCohomology E M 2)) : bettiNumber M 2 = 1 ∧ ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
      (canonicalLine E M).intersectionNumber d H < 0 := by
  obtain ⟨hb,A,hA⟩ := bettiNumber_two_and_square_one h₂ h.1 h.2.2
  refine ⟨hb,?_⟩
  rcases lt_trichotomy ((canonicalLine E M).intersectionNumber d A) 0 with hl|hz|hr
  · exact ⟨A,hA,hl⟩
  · have he := canonicalSquare_eq_square_of_rank_one hA h
    exact (h.1.ne' (by rw [he,hz]; simp)).elim
  · refine ⟨A.power (-1),?_,?_⟩
    · rw [intersectionNumber_power_left,intersectionNumber_power_right,hA]
      norm_num
    · rwa [intersectionNumber_power_right,neg_one_mul,neg_neg_iff_pos]

end ComplexGeometry
