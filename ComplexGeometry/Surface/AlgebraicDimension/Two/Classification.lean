module

import ComplexGeometry.Surface.AlgebraicDimension.Two.Negative
import ComplexGeometry.Surface.Classification.KodairaZero.Classes
import ComplexGeometry.Surface.Classification.PositiveDimension
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.ProjectivePlane.Charts
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity

/-!
# The rows of the classification in algebraic dimension two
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

include hm ha

/-- Each geometric alternative records its Kodaira dimension. All possible
comparison failures are displayed separately, including the one on a
minimal model of a connected double cover. -/
theorem IsMinimalSurface.classification_of_algebraicDimension_two_or_obstruction :
    ((kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : X → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E X ∨ IsEnriquesSurface E X ∨
          IsBiellipticSurface E X ∨ IsComplexTorus E X)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E X) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E X)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
        finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E X X) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          finrank ℂ (J.cohomology 2) := by
  by_cases hk : kodairaDimension E X = ⊥
  · rcases hm.ruled_or_plane_of_algebraicDimension_two_or_obstruction ha hk with h | he
    · exact .inl (.inl ⟨hk,h⟩)
    exact .inr he
  by_cases hz : kodairaDimension E X = 0
  · rcases hm.kodaira_zero_classes_or_obstruction hz ha with h | hb | he
    · exact .inl (.inr (.inl ⟨hz,h⟩))
    · exact .inr (.inl hb)
    exact .inr (.inr (.inl he))
  have hp := lt_of_le_of_ne (kodairaDimension_nonneg_iff.mpr hk) (Ne.symm hz)
  have hX : IsCompactComplexSurface E X :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,hm.dimension⟩
  rcases hX.classification_of_kodairaDimension_pos hp with h | h
  · exact .inl (.inr (.inr (.inl ⟨h.2,h⟩)))
  exact .inl (.inr (.inr (.inr ⟨h.2,h⟩)))

end ComplexGeometry
