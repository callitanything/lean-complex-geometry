module

import ComplexGeometry.Surface.Intersection.Adjoint.CurveAlternative
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

/-!
# The remaining anticanonical sign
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
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}

omit [ConnectedSpace M] in
/-- A consequence of proportionality to one positive class. -/
theorem IsNefOnCurves.anticanonical_of_proportional (h : H.IsNefOnCurves d)
    (hk : (canonicalLine E M).intersectionNumber d H < 0)
    (he : (0 < H.intersectionNumber d H ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d H *
        (canonicalLine E M).intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d B)) :
    0 < canonicalSquare M d ∧ ((canonicalLine E M).power (-1)).IsNefOnCurves d := by
  obtain ⟨hp,he⟩ := he
  constructor
  · have hl := he (canonicalLine E M)
    rw [intersectionNumber_comm d H (canonicalLine E M)] at hl
    exact pos_of_mul_pos_right (hl.trans_gt (mul_pos_of_neg_of_neg hk hk)) hp.le
  intro S C hc
  rw [intersectionNumber_power_left,neg_one_mul,neg_nonneg]
  apply nonpos_of_mul_nonpos_right _ hp
  rw [he C.reducedLine]
  exact mul_nonpos_of_nonpos_of_nonneg hk.le (h C hc)

theorem negative_pencil_or_anticanonical_or_excess (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
    (0 < canonicalSquare M d ∧
      ((canonicalLine E M).power (-1)).IsNefOnCurves d) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases negative_pencil_or_proportional_curve_or_excess hm hn with h | ⟨_,_,_,h,hk,he⟩ | he
  · exact Or.inl h
  · exact Or.inr (Or.inl (h.anticanonical_of_proportional hk he))
  exact Or.inr (Or.inr he)

theorem exists_negative_pencil_of_canonicalSquare_nonpos_or_excess (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) (hz : canonicalSquare M d ≤ 0) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  (negative_pencil_or_anticanonical_or_excess hm hn).imp_right fun h ↦
    h.resolve_left fun he ↦ hz.not_gt he.1

end ComplexGeometry.LineCocycle
