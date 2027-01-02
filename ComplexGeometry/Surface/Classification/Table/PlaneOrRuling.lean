module

public import ComplexGeometry.Surface.ProjectivePlane.CharacteristicNumbers
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Classification.Table.Negative
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.Table.NegativeBetti
import ComplexGeometry.Surface.Ruled.Numerical.CharacteristicNumbers
public import ComplexGeometry.Surface.ProjectivePlane.RationalDimension
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere

/-!
# Separating the plane from a ruling of genus zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped RiemannSphere ProjectivePlane

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem plane_or_rational_ruling_of_firstBettiNumber_zero (d : finrank ℂ E = 2)
    (h₁ : firstBettiNumber X = 0)
    (h : ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
        (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
        (p : X → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
      Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) :
    Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E X 0 := by
  rcases h with ⟨B,t,c,m,u,k,v,n,p,hp⟩ | he
  · have hR : IsRuledSurface E X (curveGenus B) :=
      ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩,B,t,c,m,u,k,v,n,p,rfl,hp⟩
    have hg : curveGenus B = 0 := by
      by_contra hn
      have hb := hR.one_lt_firstBettiNumber (Nat.pos_of_ne_zero hn)
      simp [h₁] at hb
    exact .inr (hg ▸ hR)
  exact .inl he

/-- The second Betti number detects the alternative and fixes both signs. -/
theorem numbers_of_plane_or_rational_ruling (d : finrank ℂ E = 2)
    (h : Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E X 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 1 ∧
      ((bettiNumber X 2 = 1 ∧ canonicalSquare X d = 9 ∧ eulerChar X = 3) ∨
       (bettiNumber X 2 = 2 ∧ canonicalSquare X d = 8 ∧ eulerChar X = 4)) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rcases h with hp | hr
  · obtain ⟨e⟩ := hp
    obtain ⟨_,hb,hχ,hk,he⟩ := ProjectivePlane.characteristic_numbers_of_plane e d
    exact ⟨hχ,.inl ⟨hb,hk,he⟩⟩
  obtain ⟨hχ,hk,he⟩ := hr.characteristic_numbers
  norm_num at hχ hk he
  exact ⟨hχ,.inr ⟨hr.secondBettiNumber_eq_two,hk,he⟩⟩

end ComplexGeometry
