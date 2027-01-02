module

import ComplexGeometry.Surface.Normalization.IrreducibleGenus
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Component.PositiveDegreeOne
import ComplexGeometry.Surface.Intersection.RankOne.Generator
import ComplexGeometry.Surface.Intersection.RankOne.SectionBound

/-!
# Canonical degree and genus of a member of the square-one system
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
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hu : H.intersectionNumber d H = 1) (hk : (canonicalLine E M).intersectionNumber d H < 0)

include h hu hk

theorem member_of_square_one_of_rank_one {s : H.sections} (hs : s ≠ 0) :
    H.IsReducedSection s {x | s.val x = 0} ∧
      IsIrreducibleAnalyticSubset E {x | s.val x = 0} ∧
      0 ≤ arithmeticGenus s ∧
      2 * arithmeticGenus s = 3 + (canonicalLine E M).intersectionNumber d H := by
  obtain ⟨hr,hc⟩ := reduced_irreducible_of_degree_one
    (fun _ C hi ↦ positive_on_curves_of_square_one hu h hk C hi) (dense_nonzero hs) hu
  have he := arithmeticGenus_adjunction_of_ne_zero d hs
  rw [hu] at he
  exact ⟨hr,hc,hr.arithmeticGenus_nonneg_of_irreducible d hc,by omega⟩

variable (ha : algebraicDimension E M = 2) (hq : finrank ℂ (holomorphicCohomology E M 1) = 0)

include ha hq

theorem generator_section_bound_or_excess :
    3 - (canonicalLine E M).intersectionNumber d H ≤ 2 * (finrank ℂ H.sections : ℤ) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases section_bound_of_rank_one_or_excess ha hq h hu hk
      (show 0 ≤ H.intersectionNumber d H by omega) with he | he
  · rw [hu,one_mul] at he
    exact Or.inl (by omega)
  exact Or.inr he

theorem canonical_degree_of_rank_one_or_excess :
    ((canonicalLine E M).intersectionNumber d H = -1 ∨
      (canonicalLine E M).intersectionNumber d H = -3) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases generator_section_bound_or_excess h hu hk ha hq with he | he
  · have := nontrivial_of_finrank_pos (show 0 < finrank ℂ H.sections by omega)
    obtain ⟨s,hs⟩ := exists_ne (0 : H.sections)
    obtain ⟨_,_,hn,hg⟩ := member_of_square_one_of_rank_one h hu hk hs
    exact Or.inl (by omega)
  exact Or.inr he

end ComplexGeometry
