module

import ComplexGeometry.Surface.ProjectivePlane.RuledOrPlane
import ComplexGeometry.Surface.MinimalModel.NefCriterion
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.ProjectivePlane.Charts

/-!
# Kodaira dimension minus infinity in algebraic dimension two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 2)
  (hk : kodairaDimension E X = ⊥)

include hm ha hk

/-- For a minimal surface in the negative row, record the bundle map or a
biholomorphism to the plane. The period obstruction includes a positive
class, even when it comes from the rational pencil argument. -/
theorem IsMinimalSurface.ruled_or_plane_of_algebraicDimension_two_or_obstruction :
    ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
        finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E X X) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          finrank ℂ (J.cohomology 2) := by
  by_cases h : (canonicalLine E X).IsNefOnCurves hm.dimension
  · rcases kodairaDimension_ne_bot_of_nef_or_obstruction ha h with hn | hb | ⟨J,hJ⟩
    · exact (hn hk).elim
    · exact .inr (.inl hb)
    exact .inr (.inr (.inl ⟨J,hJ.ne⟩))
  rcases rational_bundle_or_plane_or_obstruction hm h with hr | hp | hb | ⟨J,hJ⟩ | he
  · exact .inl (.inl hr)
  · exact .inl (.inr hp)
  · obtain ⟨A,_,_,_,_,_,hp,_⟩ := exists_positive_pencil hm.dimension ha
    exact .inr (.inl ⟨A,hp,lt_of_le_of_lt (self_le_add_right _ _) hb⟩)
  · exact .inr (.inr (.inl ⟨J,hJ.ne⟩))
  exact .inr (.inr (.inr he))

end ComplexGeometry
