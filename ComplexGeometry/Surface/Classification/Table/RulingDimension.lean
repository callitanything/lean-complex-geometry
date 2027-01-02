module

import ComplexGeometry.Surface.AlgebraicDimension.One.ModelClassification
import ComplexGeometry.Surface.MinimalModel.Existence
import ComplexGeometry.Curve.NoMaps
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Table.Negative
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
import ComplexGeometry.Surface.MinimalModel.Reduction

/-!
# The algebraic dimension of a holomorphic sphere bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- In algebraic dimension one, every surface of Kodaira dimension
minus infinity has first Betti number one, also before contraction. -/
theorem firstBetti_eq_one_of_bot_of_algebraicDimension_one (d : finrank ℂ E = 2)
    (ha : algebraicDimension E X = 1) (hk : kodairaDimension E X = ⊥) :
    firstBettiNumber X = 1 := by
  obtain ⟨M⟩ := nonempty_minimalModel (X := X) d
  have hv := (M.recognition_of_algebraicDimension_one ha).2.1.mpr hk
  exact M.firstBettiNumber_eq.trans hv.2.2

/-- This holds for every genus, including the rational base. -/
theorem IsRuledSurface.algebraicDimension_eq_two {g : ℕ} (h : IsRuledSurface E X g) :
    algebraicDimension E X = 2 := by
  rcases h.1.algebraicDimension_cases with ha | ha | ha
  · obtain ⟨B,t,c,m,u,k,v,n,p,_,hp⟩ := h.2
    exact (not_surjective_to_curve_of_algebraicDimension_zero ha hp.1 hp.2.1).elim
  · have hb := firstBetti_eq_one_of_bot_of_algebraicDimension_one h.1.dimension ha
      h.kodairaDimension_eq_bot
    rw [h.firstBettiNumber_eq] at hb
    have : 2 * g = 1 := by exact_mod_cast hb
    omega
  exact ha

theorem IsHolomorphicFiberBundle.algebraicDimension_eq_two_of_sphere
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
    (hp : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) :
    algebraicDimension E X = 2 :=
  IsRuledSurface.algebraicDimension_eq_two (g := curveGenus B)
    ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩,B,_,_,inferInstance,
      inferInstance,inferInstance,inferInstance,inferInstance,p,rfl,hp⟩

end ComplexGeometry
