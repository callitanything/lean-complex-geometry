module

import ComplexGeometry.Surface.Intersection.RankOne.PositiveSquare
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Divisor.Reduced.ReducedDivision
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

/-!
# Any two nonempty analytic hypersurfaces meet in the negative rank one case
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {d : finrank ℂ E = 2}

theorem inter_nonempty_of_rank_one (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    {S T : Set M}
    (hS : IsAnalyticHypersurface E S) (hT : IsAnalyticHypersurface E T)
    (hs : S.Nonempty) (ht : T.Nonempty) :
    (S ∩ T).Nonempty := by
  obtain ⟨A,s,hA⟩ := hS.exists_reduced_section
  obtain ⟨B,t,hB⟩ := hT.exists_reduced_section
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  have h₁ := (IsCompactDivisor.of_dense hA.dense_nonzero).intersection_neg_of_negative_curves
    h.2.1 ((hA.eq_zero_iff x).mpr hx)
  have h₂ := (IsCompactDivisor.of_dense hB.dense_nonzero).intersection_neg_of_negative_curves
    h.2.1 ((hB.eq_zero_iff y).mpr hy)
  have hp : 0 < A.intersectionNumber d B := by
    apply pos_of_mul_pos_right _ h.1.le
    rw [h.2.2]
    exact mul_pos_of_neg_of_neg h₁ h₂
  have he : commonZeros s t = S ∩ T := by
    ext z
    exact and_congr (hA.eq_zero_iff z) (hB.eq_zero_iff z)
  by_contra hn
  have hz := he.trans (not_nonempty_iff_eq_empty.mp hn)
  have hf : (commonZeros s t).Finite := hz ▸ finite_empty
  exact hp.ne' ((intersectionNumber_eq_zero_iff d hA.dense_nonzero hf).mpr hz)

end ComplexGeometry
