module

import ComplexGeometry.Surface.Intersection.RankOne.PositiveSquare
import ComplexGeometry.Surface.Fibration.Rational.FiberCriterion
import ComplexGeometry.Surface.Fibration.Wronskian.CohomologyGrowth
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Intersection.RankOne.Alternative

/-!
# Separating a rational fibration from numerical rank one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2} (hm : IsMinimalSurface E M)

/-- A fiber divisor over a point would be nonempty and have square zero.
No connectedness or regularity assumption on the fibers is needed. -/
theorem not_surjective_to_curve_of_rank_one (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) :
    ¬ Surjective p := by
  intro hs
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hd := (IsCompactDivisor.of_surjective_fiber hp (p x) hs).dense
  have hi := positive_square_of_rank_one h hd ((fiberDivisorSection_zero_iff hp (p x) x).mpr rfl)
  exact hi.ne' (fiber_line_square_zero hp hs (p x) d)

include hm in
theorem rational_fibers_or_rank_one_or_excess (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
        (hs : Surjective p), IsProperMap p ∧ (∀ b, IsConnected (p ⁻¹' {b})) ∧
        (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
        ∀ b, (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
          arithmeticGenus (fiberDivisorSection hp b) = 0 ∧
          fiberMultiplicity hp hs b = 1 ∧
          ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
            range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0) ∨
    (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases negative_pencil_or_rank_one_or_excess hm hn with ⟨_,_,_,h,ht,hi,_,hk⟩ | he
  · exact Or.inl (rational_fibers_of_free_negative_pencil hm h ht hi hk)
  exact Or.inr he

end ComplexGeometry
