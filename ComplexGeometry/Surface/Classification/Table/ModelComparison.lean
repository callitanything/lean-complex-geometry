module

import ComplexGeometry.Surface.Classification.Table.ClassVII
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Table.Membership
import ComplexGeometry.Surface.MinimalModel.ComparisonDimension
import ComplexGeometry.Surface.MinimalModel.Uniqueness

/-!
# Comparison of the minimal models in eight rows of the table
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
  (M : MinimalModel E X) (N : MinimalModel E X)

theorem hasClass_classVII_of_negative_of_ne_rational_of_ne_ruled
    {c : SurfaceClass} (hc : M.HasClass c) (hr : c ≠ .rational) (hu : c ≠ .ruled)
    (hk : kodairaDimension E X = ⊥) :
    M.HasClass .classVII := by
  have h := M.matches_of_hasClass hc
  have he : c = .classVII := by
    cases c <;> simp [SurfaceClass.Matches,hk] at h hr hu ⊢
  exact he ▸ hc

/-- In each of the eight rows outside the rational and ruled cases, there
is a unique biholomorphism commuting with the projections from X. -/
theorem comparison_of_hasClass_of_cases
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
    {c : SurfaceClass} (hc : M.HasClass c) (hr : c ≠ .rational) (hu : c ≠ .ruled) :
    M.steps = N.steps ∧
    ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space,
      ∀ x, φ (M.projection x) = N.projection x := by
  by_cases hk : kodairaDimension E X = ⊥
  · have hv := M.hasClass_classVII_of_negative_of_ne_rational_of_ne_ruled hc hr hu hk
    exact M.comparison_of_algebraicDimension_le_one N
      (M.algebraicDimension_le_one_of_classVII_of_cases h₂ hv)
  exact M.comparison N hk

end ComplexGeometry.MinimalModel
