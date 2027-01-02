module

import ComplexGeometry.Surface.AlgebraicDimension.One.Descent
import ComplexGeometry.Surface.AlgebraicDimension.One.Recognition
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.AlgebraicDimension.One.Classification
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.MinimalModel.Reduction

/-!
# Classification of any minimal model using invariants of the original surface
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  (M : MinimalModel E X) (ha : algebraicDimension E X = 1)

include ha

/-- The possible minimal models of a compact connected Hausdorff complex surface `X` of algebraic
dimension one. The surface type and the canonical order refer to the minimal model `M.Space`. The
Kodaira dimension and first Betti number are those of `X`, which may be obtained from `M.Space` by
any number of blowups. -/
theorem classification_of_algebraicDimension_one :
    IsProperlyEllipticSurface E M.Space ∨ IsClassVII E M.Space ∨
      (kodairaDimension E X = 0 ∧
        ((IsK3Surface E M.Space ∧ firstBettiNumber X = 0 ∧ canonicalOrder E M.Space = 1) ∨
          (IsSecondaryKodairaSurface E M.Space ∧ firstBettiNumber X = 1 ∧
            (canonicalOrder E M.Space = 2 ∨ canonicalOrder E M.Space = 3 ∨
              canonicalOrder E M.Space = 4 ∨ canonicalOrder E M.Space = 6)) ∨
          (IsPrimaryKodairaSurface E M.Space ∧ firstBettiNumber X = 3 ∧ canonicalOrder E M.Space = 1) ∨
          (IsComplexTorus E M.Space ∧ firstBettiNumber X = 4 ∧ canonicalOrder E M.Space = 1))) := by
  rw [M.kodairaDimension_eq,M.firstBettiNumber_eq]
  exact M.minimal.classification_of_algebraicDimension_one (M.algebraicDimension_eq_one ha)

/-- For a compact connected Hausdorff complex surface `X` of algebraic dimension one, the Kodaira
dimension and first Betti number of `X` determine the type of its minimal model. The equivalences
use the assumption on the algebraic dimension. -/
theorem recognition_of_algebraicDimension_one :
    (IsProperlyEllipticSurface E M.Space ↔ kodairaDimension E X = 1) ∧
      (IsClassVII E M.Space ↔ kodairaDimension E X = ⊥) ∧
      (IsK3Surface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0) ∧
      (IsSecondaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 1) ∧
      (IsPrimaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 3) ∧
      (IsComplexTorus E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 4) := by
  rw [M.kodairaDimension_eq,M.firstBettiNumber_eq]
  exact M.minimal.recognition_of_algebraicDimension_one (M.algebraicDimension_eq_one ha)

end ComplexGeometry.MinimalModel
