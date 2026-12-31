module

public import ComplexGeometry.Surface.Classification.Table.Algebraic
public import ComplexGeometry.Surface.AlgebraicDimension.One.ModelClassification
public import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds

/-!
# Combining the geometric alternatives in the three algebraic dimensions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module LineCocycle

open scoped ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

theorem exists_hasClass_of_algebraicDimension_one (ha : algebraicDimension E X = 1) :
    ∃ c, M.HasClass c := by
  rcases M.classification_of_algebraicDimension_one ha with h | h | ⟨_,h | h | h | h⟩
  · exact ⟨.properlyElliptic,h⟩
  · exact ⟨.classVII,h⟩
  · exact ⟨.k3,h.1⟩
  · exact ⟨.kodaira,.inr h.1⟩
  · exact ⟨.kodaira,.inl h.1⟩
  · exact ⟨.torus,h.1⟩

/-- The geometric assembly for a chosen minimal model. The two
classification inputs concern the model in algebraic dimension zero
and the original surface with its chosen model in dimension two.
The cohomological bound is used only for rationality of a ruling. -/
theorem exists_hasClass_of_cases
    (h₀ : algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (h₂ : algebraicDimension E X = 2 →
      (kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space))
    (htop : ∀ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.cohomology 2) ≤
      Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections) :
    ∃ c, M.HasClass c := by
  have hX : IsCompactComplexSurface E X := ⟨inferInstance,inferInstance,inferInstance,inferInstance,M.finrank⟩
  rcases hX.algebraicDimension_cases with ha|ha|ha
  · rcases h₀ (M.algebraicDimension_eq_zero ha) with h|h|h
    · exact ⟨.classVII,h⟩
    · exact ⟨.k3,h⟩
    · exact ⟨.torus,h⟩
  · exact M.exists_hasClass_of_algebraicDimension_one ha
  · exact M.exists_hasClass_of_algebraic_cases ha (h₂ ha)
      (fun ⟨J,hJ⟩ ↦ (htop J).not_gt hJ)

end ComplexGeometry.MinimalModel
