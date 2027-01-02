module

import ComplexGeometry.Surface.ProjectivePlane.Recognition
import ComplexGeometry.Surface.ProjectivePlane.BaseLocus
import ComplexGeometry.Surface.Intersection.RankOne.GeneratorCases
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.ProjectivePlane.Charts

/-!
# The rank one case gives the plane or an anticanonical pencil
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped ENat ProjectivePlane

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}

theorem plane_or_anticanonical_pencil_of_rank_one (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨
    ((firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∧
      ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
        (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∧
        Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∧
        Nonempty ((canonicalLine E M).Iso (H.power (-1))) ∧
        (canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧
        (∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∧
        (∃! x : M, ∀ s : H.sections, s.val x = 0)) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases rank_one_generator_cases_or_obstruction ha h with
    ⟨hn,H,hu,hp,hb,hi,(⟨hk,hs,hg⟩|⟨_,hs,_⟩)⟩|he
  · rw [hk] at hi
    exact Or.inr (Or.inl ⟨hn,H,hu,hp,hb,hi,hk,hs,hg,
      existsUnique_basePoint_of_finrank_two hu hp hs⟩)
  · exact Or.inl (nonempty_planeEquiv_of_square_one hu hp hs)
  · exact Or.inr (Or.inr he)

end ComplexGeometry
