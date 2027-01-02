module

import ComplexGeometry.Surface.Cover.RootThreeTerms
import ComplexGeometry.Surface.Intersection.RankOne.Structure
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Intersection.Pairing.Torsion

/-!
# Irregularity of a connected root cover in the negative rank one case
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.Root

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

theorem second_vanishes_or_excess {κ : Type*} {P : LineCocycle E M κ}
    (hp : P.IsNefOnCurves d) (hk : (canonicalLine E M).intersectionNumber d P < 0) :
    finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 2) = 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  have h : L.IsTorsion := ⟨n,hn,s,hs⟩
  refine or_iff_not_imp_right.mpr fun he ↦ ?_
  rw [finrank_holomorphicCohomology]
  exact Finset.sum_eq_zero fun i _ ↦
    (h.second_vanishes_or_excess hp hk (-(i.val : ℤ))).resolve_right he

variable [ConnectedSpace (L.Root s hn hs)]

theorem irregularity_of_rank_one_or_excess
    (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    (finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 1) : ℤ) - 1 =
      n * (finrank ℂ (holomorphicCohomology E M 1) - 1 : ℤ) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  refine or_iff_not_imp_right.mpr fun he ↦ ?_
  have hk : (canonicalLine E M).intersectionNumber d ((canonicalLine E M).power (-1)) < 0 := by
    rw [intersectionNumber_power_right,neg_one_mul,neg_neg_iff_pos]
    exact h.1
  have hv := (second_vanishes_or_excess (s := s) (hn := hn) (hs := hs)
    (anticanonical_isNefOnCurves_of_rank_one h) hk).resolve_right he
  have ht := three_terms_eq_mul (s := s) (hn := hn) (hs := hs) d ha
  have := (subsingleton_holomorphic_two_or_excess_of_rank_one h).resolve_right he
  rw [hv,finrank_zero_of_subsingleton (M := holomorphicCohomology E M 2)] at ht
  simp only [Nat.cast_zero,add_zero] at ht
  simpa only [← mul_neg,neg_sub] using congrArg Neg.neg ht

end ComplexGeometry.LineCocycle.Root
