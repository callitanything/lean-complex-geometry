module

public import ComplexGeometry.Surface.Classification.Table.Membership
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import ComplexGeometry.Surface.Classification.Table.NegativeBetti
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.MinimalModel.Reduction

/-!
# Class VII and algebraic dimension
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

/-- The plane and all sphere bundles have even first Betti number.
Only the dimension-two classification is used here. -/
theorem algebraicDimension_le_one_of_classVII_of_cases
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
    (hv : M.HasClass .classVII) :
    algebraicDimension E X ≤ 1 := by
  have hX : IsCompactComplexSurface E X := ⟨inferInstance,inferInstance,inferInstance,inferInstance,M.finrank⟩
  rcases hX.algebraicDimension_cases with ha|ha|ha
  · rw [ha]; exact zero_le_one
  · exact ha.le
  obtain ⟨hk,hb⟩ : kodairaDimension E X = ⊥ ∧ firstBettiNumber X = 1 :=
    M.matches_of_hasClass hv
  rw [M.firstBettiNumber_eq] at hb
  have h := h₂ ha
  rw [hk] at h
  rcases h with ⟨_,h⟩ | ⟨he,_⟩ | ⟨he,_⟩ | ⟨he,_⟩
  · rcases h with ⟨B,t,c,i,u,k,v,n,p,hp⟩ | e
    · have hr : IsRuledSurface E M.Space (curveGenus B) :=
        ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,M.finrank⟩,B,_,_,i,u,k,v,n,p,rfl,hp⟩
      rw [hr.firstBettiNumber_eq] at hb
      have hw : 2 * curveGenus B = 1 := by exact_mod_cast hb
      omega
    have hz := (isRationalSurface_of_plane M.finrank e.some).firstBettiNumber_eq_zero
    exact (zero_ne_one (hz.symm.trans hb)).elim
  · simp at he
  · simp at he
  · simp at he

end ComplexGeometry.MinimalModel
