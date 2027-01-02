module

import ComplexGeometry.Surface.Intersection.RankOne.DoubleObstruction
import ComplexGeometry.Surface.AlgebraicDimension.Zero.EulerZero
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Cover.RootBetti
import ComplexGeometry.Surface.Intersection.RankOne.Homology
import ComplexGeometry.Surface.Intersection.RankOne.Structure

/-!
# The numerical invariants in the negative rank one case
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}

theorem rank_one_invariants_or_obstruction (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    (firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases le_or_gt ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞)
      (firstBettiNumber M + 1) with hq | hq
  · rcases firstBettiNumber_eq_zero_of_rank_one_or_excess ha hq h with hb | hu
    · rcases subsingleton_holomorphic_two_or_excess_of_rank_one h with h₂ | hu
      · exact Or.inl ⟨hb,(bettiNumber_two_and_square_one h₂ h.1 h.2.2).1,
          (irregularity_zero_iff_of_betti_bound hq).mpr hb,h₂,kodairaDimension_eq_bot_of_rank_one h⟩
      exact Or.inr (Or.inr (Or.inl hu))
    exact Or.inr (Or.inr hu)
  exact Or.inr (Or.inl hq)

end ComplexGeometry
