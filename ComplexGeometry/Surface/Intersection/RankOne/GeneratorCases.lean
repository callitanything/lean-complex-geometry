module

import ComplexGeometry.Surface.Intersection.RankOne.Invariants
import ComplexGeometry.Surface.Intersection.RankOne.GeneratorDimension
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Intersection.RankOne.Generator
import ComplexGeometry.Surface.Intersection.RankOne.Picard

/-!
# The two possible systems on a positive generator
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

theorem rank_one_generator_cases_or_obstruction (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    ((firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∧
      ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
        (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∧
        Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∧
        Nonempty ((canonicalLine E M).Iso
      (H.power ((canonicalLine E M).intersectionNumber d H))) ∧
        (((canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧ ∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∨
          ((canonicalLine E M).intersectionNumber d H = -3 ∧
        finrank ℂ H.sections = 3 ∧ ∀ s : H.sections, s ≠ 0 →
          ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧ range i = {x | s.val x = 0}))) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) := by
  refine or_iff_not_imp_right.mpr fun he ↦ ?_
  have hi : ¬ (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) := fun hx ↦ he (Or.inr (Or.inl hx))
  have hn := (rank_one_invariants_or_obstruction ha h).resolve_right he
  have hq := hn.2.2.1
  obtain ⟨_,H,hu,hk⟩ := exists_square_one_negative_of_rank_one h hn.2.2.2.1
  exact ⟨hn,H,hu,fun _ C hc ↦ positive_on_curves_of_square_one hu h hk C hc,
    (picard_bijective_of_rank_one_or_excess ha hq h hu hk).resolve_right hi,
    (canonical_iso_power_of_rank_one_or_excess ha hq h hu hk).resolve_right hi,
    (generator_cases_of_rank_one_or_excess h hu hk ha hq).resolve_right hi⟩

end ComplexGeometry
