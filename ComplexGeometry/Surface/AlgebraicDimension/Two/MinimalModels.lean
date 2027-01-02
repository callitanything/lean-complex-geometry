module

import ComplexGeometry.Surface.AlgebraicDimension.Two.Classification
import ComplexGeometry.Surface.MinimalModel.Meromorphic
public import ComplexGeometry.Surface.MinimalModel.Invariants
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.ProjectivePlane.Charts
public import ComplexGeometry.Surface.TorusCover.TorusRecognition

/-!
# Classification of every minimal model in algebraic dimension two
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
  (M : MinimalModel E X) (ha : algebraicDimension E X = 2)

include ha

/-- The algebraic and Kodaira dimensions refer to the original surface.
The geometric alternatives and the comparison tests refer to the
chosen minimal model, with the last test on a model of a double cover. -/
theorem MinimalModel.classification_of_algebraicDimension_two_or_obstruction :
    ((kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
        Module.finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M.Space M.Space) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, Module.finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          Module.finrank ℂ (J.cohomology 2) := by
  rw [M.kodairaDimension_eq]
  exact M.minimal.classification_of_algebraicDimension_two_or_obstruction
    (M.algebraicDimension_eq.symm.trans ha)

end ComplexGeometry
