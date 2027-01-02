module

import ComplexGeometry.Surface.Intersection.Adjoint.ProportionalCase
import ComplexGeometry.Surface.MinimalModel.CurveCriterion
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Intersection.Adjoint.Effective
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Divisor.Cohomology.CompactRiemannRoch
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The first alternatives when the canonical curve test fails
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
/-- Algebraic dimension two follows from minimality and the failure
of the canonical curve test. The middle alternative concerns one
reduced irreducible curve and the canonical class. -/
theorem negative_pencil_or_proportional_curve_or_excess
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
    (∃ (S : Set M) (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S ∧
      let H := C.reducedLine
      H.IsNefOnCurves d ∧ (canonicalLine E M).intersectionNumber d H < 0 ∧
      (0 < H.intersectionNumber d H ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d H *
        (canonicalLine E M).intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  have ha := (hm.dimensions_of_not_canonical_nef hn).1
  obtain ⟨S,C,hC,hk⟩ : ∃ (S : Set M) (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S ∧ (canonicalLine E M).intersectionNumber d C.reducedLine < 0 := by
    by_contra! he
    exact hn (fun S C hC ↦ he S C hC)
  have hr := C.isReduced_reducedSection
  have h := hr.isNefOnCurves_of_canonical_neg hm hC hk
  rcases h.negative_pencil_or_proportional_or_excess hm ha hk with hp | he | he
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨S,C,hC,h,hk,he⟩)
  exact Or.inr (Or.inr he)

end ComplexGeometry.LineCocycle
