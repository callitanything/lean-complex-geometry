module

public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Surface.Intersection.Adjoint.Effective
import ComplexGeometry.Surface.Intersection.Adjoint.ProportionalCase

/-!
# How every curve of negative canonical degree constrains the pairing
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
/-- In the absence of the pencil and the top cohomology alternative,
every curve of negative canonical degree annihilates the orthogonal lines. -/
theorem negative_pencil_or_orthogonal_curves_or_excess (ha : algebraicDimension E M = 2) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → (canonicalLine E M).intersectionNumber d C.reducedLine < 0 →
      ∀ B : LineCocycle E M M, (canonicalLine E M).intersectionNumber d B = 0 →
        C.reducedLine.intersectionNumber d B = 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases h : ∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0
  · exact Or.inl h
  right
  by_cases he : ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)
  · exact Or.inr he
  left
  intro S C hi hk B hb
  have hg := C.isReduced_reducedSection.isNefOnCurves_of_canonical_neg hm hi hk
  have ht := (hg.negative_pencil_or_proportional_or_excess hm ha hk).resolve_left h
  obtain ⟨_,hp⟩ := ht.resolve_right he
  have hs := hp B
  rw [hb,mul_zero] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left hk.ne

end ComplexGeometry.LineCocycle
