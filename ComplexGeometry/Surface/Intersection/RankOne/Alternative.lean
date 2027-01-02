module

import ComplexGeometry.Surface.Intersection.RankOne.Pairing
import ComplexGeometry.Surface.Intersection.RankOne.NegativeComponents
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Surface.Intersection.Adjoint.Anticanonical
import ComplexGeometry.Surface.Intersection.Adjoint.CurveAlternative
import ComplexGeometry.Surface.Intersection.RankOne.Exclusion
import ComplexGeometry.Surface.MinimalModel.CurveCriterion

/-!
# The numerical rank one alternative for the whole surface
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
variable {d : finrank ℂ E = 2} (hm : IsMinimalSurface E M)

include hm in
/-- In the middle case the anticanonical degree is positive on every
irreducible curve and the intersection form on holomorphic lines has rank one.
No identification of the surface with a projective plane is made here. -/
theorem negative_pencil_or_rank_one_or_excess (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
    (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases he : ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)
  · exact Or.inr (Or.inr he)
  have ha := (hm.dimensions_of_not_canonical_nef hn).1
  rcases (negative_pencil_or_proportional_curve_or_excess hm hn).imp_right
    (fun v ↦ v.resolve_right he) with h | ⟨S,C,hi,h,hk,hp⟩
  · exact Or.inl h
  rcases (negative_pencil_or_orthogonal_curves_or_excess hm ha).imp_right
    (fun v ↦ v.resolve_right he) with v | hc
  · exact Or.inl v
  obtain ⟨hh,hg⟩ := h.anticanonical_of_proportional hk hp
  have hu := C.isReduced_reducedSection.dense_nonzero
  have hf := hc C hi hk
  refine Or.inr (Or.inl ⟨hh,?_,fun A B ↦
    (rank_one_pairing_or_excess hg hc hu hp.1 hf hh A B).resolve_right he⟩)
  intro T D hD
  have hd := hg D hD
  rw [intersectionNumber_power_left,neg_one_mul,neg_nonneg] at hd
  refine hd.lt_of_ne ?_
  intro ho
  obtain ⟨x,hx⟩ := hD.nonempty
  have hr := D.isReduced_reducedSection
  have hs : D.reducedSection ≠ 0 := by
    obtain ⟨y,hy⟩ := hr.dense_nonzero.nonempty
    intro hz
    exact hy (by rw [hz]; rfl)
  exact (nowhere_zero_of_orthogonal_or_excess hg hc hu hp.1 hf hh hs ho).resolve_right he x
    ((hr.eq_zero_iff x).mpr hx)

end ComplexGeometry.LineCocycle
