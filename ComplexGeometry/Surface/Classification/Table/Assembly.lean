module

public import ComplexGeometry.Surface.Classification.Table.Cases
public import ComplexGeometry.Surface.Classification.Table.CommonClass
public import ComplexGeometry.Surface.Classification.Table.ModelComparison

/-!
# The ten classes and the comparison of minimal models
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

/-- Geometric assembly for BHPV VI.1.1, with the two remaining
dimension classifications and the top cohomology bound as inputs.
Class uniqueness includes all ten rows. The last clause concerns
only the eight rows outside the rational and ruled cases. -/
theorem ten_classes_and_comparison_of_cases (d : finrank ℂ E = 2)
    (h₀ : ∀ M : MinimalModel E X, algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (h₂ : ∀ M : MinimalModel E X, algebraicDimension E X = 2 →
      (kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space))
    (htop : ∀ (M : MinimalModel E X) (J : LineCocycle E M.Space M.Space),
      Module.finrank ℂ (J.cohomology 2) ≤
      Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections) :
    (∃ M : MinimalModel E X, ∃ c, M.HasClass c) ∧
      (∃! c : SurfaceClass, ∀ M : MinimalModel E X, M.HasClass c) ∧
      (∀ M : MinimalModel E X, ∀ c : SurfaceClass,
        M.HasClass c ↔ c.Matches (kodairaDimension E X) (firstBettiNumber X)
          (firstPluricanonicalDegree E X)) ∧
      (∀ (M N : MinimalModel E X) (c : SurfaceClass), M.HasClass c →
        c ≠ .rational → c ≠ .ruled →
        M.steps = N.steps ∧ ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space,
          ∀ x, φ (M.projection x) = N.projection x) := by
  have he (M : MinimalModel E X) := M.exists_hasClass_of_cases (h₀ M) (h₂ M) (htop M)
  obtain ⟨hs,hc,hr⟩ := ten_classes_of_membership d he
  exact ⟨hs,hc,hr,fun M N _ h hn hu ↦ M.comparison_of_hasClass_of_cases N (h₂ M) h hn hu⟩

end ComplexGeometry
