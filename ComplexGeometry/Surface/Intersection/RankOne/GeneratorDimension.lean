module

import ComplexGeometry.Surface.Intersection.RankOne.MemberGenus
import ComplexGeometry.Surface.Divisor.Component.IrreducibleDegreeOne
import ComplexGeometry.Divisor.Structure.SectionIncrement
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.Surface.Normalization.IrreducibleGenus

/-!
# Dimensions of the two possible square-one linear systems
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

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

theorem finrank_le_three_of_square_one {s : H.sections} (hs : s ≠ 0) :
    finrank ℂ H.sections ≤ 3 ∧
      (2 < finrank ℂ H.sections → arithmeticGenus s = 0) := by
  obtain ⟨hr,hi,_⟩ := member_of_square_one_of_rank_one h hu hk hs
  obtain ⟨hle,hg⟩ := hr.finrank_of_irreducible_degree_one hi hu
  have h₁ := finrank_sections_le_add_divisor H hr.dense_nonzero
  have ht : (H.homLine H).IsTrivial := isTrivial_homLine_iff.mpr ⟨Iso.refl H⟩
  rw [ht.finrank_eq_one] at h₁
  exact ⟨by omega,fun h₂ ↦ hg (by omega)⟩

theorem generator_cases_of_rank_one_or_excess
    (ha : algebraicDimension E M = 2) (hq : finrank ℂ (holomorphicCohomology E M 1) = 0) :
    (((canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧ ∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∨
      ((canonicalLine E M).intersectionNumber d H = -3 ∧
        finrank ℂ H.sections = 3 ∧ ∀ s : H.sections, s ≠ 0 →
          ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧ range i = {x | s.val x = 0})) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  refine or_iff_not_imp_right.mpr fun he ↦ ?_
  have hr := (generator_section_bound_or_excess h hu hk ha hq).resolve_right he
  have := nontrivial_of_finrank_pos (show 0 < finrank ℂ H.sections by omega)
  obtain ⟨s,hs⟩ := exists_ne (0 : H.sections)
  obtain ⟨hle,hg⟩ := finrank_le_three_of_square_one h hu hk hs
  rcases (canonical_degree_of_rank_one_or_excess h hu hk ha hq).resolve_right he with hd | hd
  · have hgs := (member_of_square_one_of_rank_one h hu hk hs).2.2.2
    refine Or.inl ⟨hd,by omega,fun t ht ↦ ?_⟩
    have hgt := (member_of_square_one_of_rank_one h hu hk ht).2.2.2
    omega
  · refine Or.inr ⟨hd,by omega,fun t ht ↦ ?_⟩
    obtain ⟨ht',hi,_,hg'⟩ := member_of_square_one_of_rank_one h hu hk ht
    exact (ht'.arithmeticGenus_eq_zero_iff_rational d hi).mp (by omega)

end ComplexGeometry
