module

import ComplexGeometry.Surface.AlgebraicDimension.One.ModelClassification
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.AlgebraicDimension.One.Descent
import ComplexGeometry.Surface.AlgebraicDimension.One.Fibration
import ComplexGeometry.Surface.MinimalModel.Existence

/-!
# A common elliptic fibration and the classification on every minimal model
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 1)

include d ha

/-- One fibration on the original surface descends to each minimal model.
The six alternatives concern those minimal surfaces. -/
theorem classification_of_algebraicDimension_one :
    Nonempty (MinimalModel E X) ∧
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsEllipticFibration E p ∧
        ∀ M : MinimalModel E X, algebraicDimension E M.Space = 1 ∧
          (∃! q : M.Space → B, IsEllipticFibration E q ∧ IsRelativelyMinimal E q ∧
            q ∘ M.projection = p) ∧
          (IsProperlyEllipticSurface E M.Space ∨ IsClassVII E M.Space ∨
            IsK3Surface E M.Space ∨ IsSecondaryKodairaSurface E M.Space ∨
            IsPrimaryKodairaSurface E M.Space ∨ IsComplexTorus E M.Space) := by
  obtain ⟨B,t,c,m,hT,hK,hC,hn,p,f⟩ := exists_ellipticFibration_of_algebraicDimension_one d ha
  refine ⟨nonempty_minimalModel d,B,t,c,m,hT,hK,hC,hn,p,f,?_⟩
  intro M
  refine ⟨M.algebraicDimension_eq_one ha,M.existsUnique_elliptic_descend ha f,?_⟩
  rcases M.classification_of_algebraicDimension_one ha with h|h|⟨_,h|h|h|h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.1))
  · exact .inr (.inr (.inr (.inl h.1)))
  · exact .inr (.inr (.inr (.inr (.inl h.1))))
  · exact .inr (.inr (.inr (.inr (.inr h.1))))

end ComplexGeometry
