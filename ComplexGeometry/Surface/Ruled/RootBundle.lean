module

import ComplexGeometry.Surface.Cover.RootBetti
import ComplexGeometry.Surface.Ruled.DoubleCover
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Root.RootCover

/-!
# Rulings on the minimal models of connected double root covers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.Root

open Module

open scoped ENat RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {L : LineCocycle E M ι}
  {s : (L.power (2 : ℕ)).sections} {hn : 0 < (2 : ℕ)} {hs : ∀ x, s.val x ≠ 0}
variable [ConnectedSpace (L.Root s hn hs)]

/-- Every minimal model is covered by the same argument. The two top
cohomology comparisons concern the base surface and the chosen model. -/
theorem rational_bundle_of_rank_one_or_excess
    (ha : algebraicDimension E M = 2)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (m : MinimalModel E (L.Root s hn hs)) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : m.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases secondBetti_le_four_of_rank_one_or_excess
      (s := s) (hn := hn) (hs := hs) ha hq h with hb | he
  · exact rational_bundle_of_double_cover_or_excess ha (kodairaDimension_eq_bot_of_rank_one h)
      h isLocalDiffeomorph_base card_fiber (lt_of_le_of_lt hb (by decide)) m
  exact Or.inr (Or.inl he)

end ComplexGeometry.LineCocycle.Root
