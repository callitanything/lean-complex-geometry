module

import ComplexGeometry.Surface.Intersection.RankOne.SectionBound
import ComplexGeometry.Surface.Divisor.Component.PositiveDegreeOne
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Intersection.RankOne.Generator
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The full Picard group in the negative rank one case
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
    (ha : algebraicDimension E M = 2) (hq : finrank ℂ (holomorphicCohomology E M 1) = 0)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hu : H.intersectionNumber d H = 1) (hk : (canonicalLine E M).intersectionNumber d H < 0)

include ha hq h hu hk

theorem isTrivial_of_rank_one_degree_zero_or_excess
    (hl : H.intersectionNumber d L = 0) :
    L.IsTrivial ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases section_bound_of_rank_one_or_excess ha hq h hu hk hl.ge with ht | he
  · rw [hl,zero_mul] at ht
    have := nontrivial_of_finrank_pos (show 0 < finrank ℂ L.sections by omega)
    obtain ⟨s,hs⟩ := exists_ne (0 : L.sections)
    exact Or.inl ⟨s,nowhere_zero_of_nonpositive_degree
      (fun _ C hc ↦ positive_on_curves_of_square_one hu h hk C hc) (dense_nonzero hs) hl.le⟩
  exact Or.inr he

theorem iso_power_of_rank_one_or_excess (L : LineCocycle E M ι) :
    Nonempty (L.Iso (H.power (H.intersectionNumber d L))) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rw [← isTrivial_homLine_iff]
  apply isTrivial_of_rank_one_degree_zero_or_excess ha hq h hu hk
  rw [intersectionNumber_homLine_right,intersectionNumber_power_right,hu,mul_one,sub_self]

theorem picard_bijective_of_rank_one_or_excess :
    Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  refine or_iff_not_imp_right.mpr fun he ↦ ⟨?_,?_⟩
  · intro m n hmn
    change H.picardClass ^ m = H.picardClass ^ n at hmn
    rw [← picardClass_power,← picardClass_power,picardClass_eq_iff] at hmn
    obtain ⟨e⟩ := hmn
    simpa only [intersectionNumber_power_right,hu,mul_one] using
      e.intersectionNumber_right d H
  · intro a
    obtain ⟨A,rfl⟩ := PicardGroup.exists_presentation a
    obtain ⟨e⟩ := (iso_power_of_rank_one_or_excess ha hq h hu hk A).resolve_right he
    exact ⟨H.intersectionNumber d A,(H.picardClass_power _).symm.trans e.picardClass_eq.symm⟩

theorem canonical_iso_power_of_rank_one_or_excess :
    Nonempty ((canonicalLine E M).Iso
      (H.power ((canonicalLine E M).intersectionNumber d H))) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rw [intersectionNumber_comm d (canonicalLine E M)]
  exact iso_power_of_rank_one_or_excess ha hq h hu hk _

end ComplexGeometry
