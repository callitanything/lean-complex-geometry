module

import ComplexGeometry.Surface.ProjectivePlane.PencilAlternative
import ComplexGeometry.Surface.Ruled.NonNef
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.ProjectivePlane.Charts
import ComplexGeometry.Surface.MinimalModel.CurveCriterion

/-!
# The ruled and plane cases from a negative canonical degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped ENat RiemannSphere ProjectivePlane

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}

/-- There remains a geometric pencil alternative in addition to
the numerical obstructions to the cohomology comparisons. -/
theorem rational_bundle_or_plane_or_pencil (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨
    ((0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∧
      (firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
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
  rcases rational_bundle_or_rank_one_or_excess hm hn with hr|h|he
  · exact Or.inl hr
  · have ha := (hm.dimensions_of_not_canonical_nef hn).1
    rcases plane_or_anticanonical_pencil_of_rank_one ha h with hi|hp|he
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl ⟨h,hp⟩))
    · exact Or.inr (Or.inr (Or.inr he))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))

end ComplexGeometry
