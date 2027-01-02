module

public import ComplexGeometry.Surface.MinimalModel.Descent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Identity, composition and inverse for the induced maps of minimal models
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace MinimalModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]

  [CompactSpace X] [ConnectedSpace X] (M : MinimalModel E X) (N : MinimalModel E Y)
  (hk : kodairaDimension E X ≠ ⊥) (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y)

@[simp] theorem descendEquiv_refl :
    M.descendEquiv M hk (Diffeomorph.refl _ X ∞) = Diffeomorph.refl _ M.Space ∞ :=
  M.descendEquiv_eq M hk _ fun _ ↦ rfl

variable [CompactSpace Y] [ConnectedSpace Y] (hk' : kodairaDimension E Y ≠ ⊥)

theorem descendEquiv_symm :
    N.descendEquiv M hk' φ.symm = (M.descendEquiv N hk φ).symm := by
  apply N.descendEquiv_eq M hk' φ.symm
  intro y
  apply (M.descendEquiv N hk φ).injective
  change M.descendEquiv N hk φ ((M.descendEquiv N hk φ).symm (N.projection y)) =
    M.descendEquiv N hk φ (M.projection (φ.symm y))
  rw [Diffeomorph.apply_symm_apply,descendEquiv_projection,φ.apply_symm_apply]

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace E Z]
  [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z] (P : MinimalModel E Z)

theorem descendEquiv_trans (ψ : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Z) :
    M.descendEquiv P hk (φ.trans ψ) =
      (M.descendEquiv N hk φ).trans (N.descendEquiv P hk' ψ) := by
  apply M.descendEquiv_eq P hk (φ.trans ψ)
  intro x
  rw [Diffeomorph.coe_trans,comp_apply,descendEquiv_projection,descendEquiv_projection]
  rfl

end MinimalModel

end ComplexGeometry
