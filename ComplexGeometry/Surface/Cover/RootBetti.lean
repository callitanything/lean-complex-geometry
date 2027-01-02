module

import ComplexGeometry.Surface.Cover.RootIrregularity
import ComplexGeometry.Surface.Cover.IrregularityBound
import ComplexGeometry.Surface.Intersection.RankOne.Congruence
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Root.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.Surface.Intersection.MemberEstimate
import ComplexGeometry.Surface.Intersection.RankOne.Structure

/-!
# A small second Betti number on a connected double root cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}

theorem kodairaDimension_eq_bot_of_rank_one
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    kodairaDimension E M = ⊥ := by
  apply (kodairaDimension_eq_bot_iff E M).mpr
  intro m hm
  apply (anticanonical_isNefOnCurves_of_rank_one h).finrank_zero_of_neg
    (K := (canonicalLine E M).power m)
  rw [intersectionNumber_power_right,intersectionNumber_power_left,neg_one_mul]
  exact mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hm) (neg_neg_of_pos h.1)

variable {ι : Type*} {L : LineCocycle E M ι}
  {s : (L.power (2 : ℕ)).sections} {hn : 0 < (2 : ℕ)} {hs : ∀ x, s.val x ≠ 0}
variable [ConnectedSpace (L.Root s hn hs)]

theorem LineCocycle.Root.secondBetti_le_four_of_rank_one_or_excess
    (ha : algebraicDimension E M = 2)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    (bettiNumber (L.Root s hn hs) 2).toNat ≤ 4 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  refine or_iff_not_imp_right.mpr fun he ↦ ?_
  have hb := ((rank_one_congruence_or_excess ha h).resolve_right he).1
  have ht := (irregularity_of_rank_one_or_excess (s := s) (hn := hn) (hs := hs) ha h).resolve_right he
  norm_num at ht
  exact secondBetti_bound_of_double_irregularity d isCoveringMap_base card_fiber hb hq ht

end ComplexGeometry
