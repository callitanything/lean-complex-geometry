module

import ComplexGeometry.Manifold.Modification.Cancellation
public import ComplexGeometry.Surface.MinimalModel.Basic
import ComplexGeometry.Surface.MinimalModel.Comparison
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Biholomorphisms descend faithfully to the minimal models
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

include hk in
theorem existsUnique_descendEquiv :
    ∃! ψ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space,
      ∀ x, ψ (M.projection x) = N.projection (φ x) := by
  let := Module.finite_of_finrank_pos (R := ℂ) (M := E) (by rw [M.finrank]; decide)
  exact (M.sequence.comparison (N.sequence.comp_equiv φ) M.minimal N.minimal hk).2

/-- The map induced by a biholomorphism between the original surfaces. -/
def descendEquiv : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space :=
  (M.existsUnique_descendEquiv N hk φ).choose

@[simp] theorem descendEquiv_projection (x : X) :
    M.descendEquiv N hk φ (M.projection x) = N.projection (φ x) :=
  (M.existsUnique_descendEquiv N hk φ).choose_spec.1 x

theorem descendEquiv_eq {ψ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space}
    (hψ : ∀ x, ψ (M.projection x) = N.projection (φ x)) :
    M.descendEquiv N hk φ = ψ :=
  ((M.existsUnique_descendEquiv N hk φ).choose_spec.2 ψ hψ).symm

theorem injective_descendEquiv : Injective (M.descendEquiv N hk) := by
  intro f g he
  apply Diffeomorph.ext
  have h : N.projection ∘ f = N.projection ∘ g := by
    funext x
    rw [comp_apply,comp_apply,← M.descendEquiv_projection N hk f,
      ← M.descendEquiv_projection N hk g,he]
  exact congrFun (N.isModificationOffFinite.eq_of_comp_eq_of_open f.continuous
    f.toHomeomorph.isOpenMap g.continuous h)

end MinimalModel

end ComplexGeometry
