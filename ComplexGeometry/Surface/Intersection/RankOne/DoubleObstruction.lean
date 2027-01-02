module

import ComplexGeometry.LineBundle.Root.Cover.DoubleInvolution
import ComplexGeometry.Surface.Ruled.DoubleRuling
import ComplexGeometry.Surface.Ruled.RootBundle
import ComplexGeometry.LineBundle.Exponential.TorsionBetti
import ComplexGeometry.LineBundle.Root.Component.Degree
import ComplexGeometry.Surface.MinimalModel.Existence
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Root.RootCover

/-!
# The obstruction from a connected double cover to positive first Betti number
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped ENat RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {L : LineCocycle E M ι}
  {s : (L.power (2 : ℕ)).sections} {hn : 0 < (2 : ℕ)} {hs : ∀ x, s.val x ≠ 0}
variable [ConnectedSpace (L.Root s hn hs)]

theorem LineCocycle.Root.firstBettiNumber_eq_zero_of_rank_one_or_excess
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
    firstBettiNumber M = 0 ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases rational_bundle_of_rank_one_or_excess ha hq h m with
    ⟨B,t,c,d',v,k,l,u,f,hf⟩ | hu
  · obtain ⟨σ,hσ,_,_,he⟩ := exists_pair_involution (s := s) (hn := hn) (hs := hs)
    exact Or.inl (firstBettiNumber_eq_zero_of_ruled_pair_of_rank_one h
      isLocalDiffeomorph_base surjective_base hσ he m hf)
  exact Or.inr hu

/-- The top-degree alternatives are localized to the original surface
and a minimal model of a connected double root cover. -/
theorem firstBettiNumber_eq_zero_of_rank_one_or_excess
    (ha : algebraicDimension E M = 2)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    firstBettiNumber M = 0 ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hb : firstBettiNumber M = 0
  · exact Or.inl hb
  obtain ⟨P,_,ho⟩ := exists_firstChern_eq_zero_orderOf E (pos_of_ne_zero hb) (by decide : 0 < 2)
  obtain ⟨t,ht⟩ := (P.isTrivial_natPower_iff 2).mpr (dvd_of_eq ho)
  let : ConnectedSpace (P.Root t (by decide) ht) := Root.connectedSpace_of_orderOf ho.symm
  obtain ⟨m⟩ := nonempty_minimalModel (X := P.Root t (by decide) ht) d
  rcases Root.firstBettiNumber_eq_zero_of_rank_one_or_excess ha hq h m with hz | he | he
  · exact Or.inl hz
  · exact Or.inr (Or.inl he)
  exact Or.inr (Or.inr ⟨P,t,ht,inferInstance,m,he⟩)

end ComplexGeometry
