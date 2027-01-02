module

import ComplexGeometry.Surface.MinimalModel.Comparison
public import ComplexGeometry.Surface.MinimalModel.Basic
import ComplexGeometry.Surface.MinimalModel.Existence
import ComplexGeometry.Surface.MinimalModel.Factorization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Uniqueness of minimal models in nonnegative Kodaira dimension

This comparison concerns models equipped with actual sequences of point
blow-downs. It uses neither a factorization theorem for arbitrary
modifications nor a resolution of indeterminacies.

The original surface and the targets lie in `Type` as in the comparison of
blowdown sequences. The chart model may lie in a larger universe.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace MinimalModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]

  [CompactSpace X] [ConnectedSpace X] (M N : MinimalModel E X) (hk : kodairaDimension E X ≠ ⊥)

include hk

theorem existsUnique_factor {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y] {d : ℕ} {q : X → Y}
    (hq : IsBlowdownSequence E d q) :
    d ≤ M.steps ∧ ∃! r : Y → M.Space,
      IsBlowdownSequence E (M.steps - d) r ∧ r ∘ q = M.projection := by
  let := Module.finite_of_finrank_eq_succ M.minimal.dimension
  exact M.sequence.existsUnique_factor M.minimal hk hq

theorem comparison : M.steps = N.steps ∧
    ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space, ∀ x, φ (M.projection x) = N.projection x := by
  let := Module.finite_of_finrank_eq_succ M.minimal.dimension
  exact M.sequence.comparison N.sequence M.minimal N.minimal hk

theorem steps_eq_steps : M.steps = N.steps := (M.comparison N hk).1

/-- If the original compact connected Hausdorff surface has Kodaira dimension different from minus
infinity, a unique biholomorphism between the minimal models commutes with the projections. -/
theorem existsUnique_equiv :
    ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space, ∀ x, φ (M.projection x) = N.projection x :=
  (M.comparison N hk).2

theorem projection_eq_iff (x y : X) :
    M.projection x = M.projection y ↔ N.projection x = N.projection y := by
  obtain ⟨φ,hφ,_⟩ := M.existsUnique_equiv N hk
  rw [← hφ x,← hφ y]
  exact ⟨congrArg φ,fun h ↦ φ.injective h⟩

end MinimalModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]

  [CompactSpace X] [ConnectedSpace X] (M N : MinimalModel E X) (hk : kodairaDimension E X ≠ ⊥)

include hk in
theorem exists_minimalModel_with_comparison (hd : Module.finrank ℂ E = 2) :
    ∃ M : MinimalModel E X, ∀ N : MinimalModel E X, M.steps = N.steps ∧
      ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space, ∀ x, φ (M.projection x) = N.projection x := by
  obtain ⟨M⟩ := nonempty_minimalModel (X := X) hd
  exact ⟨M,fun N ↦ M.comparison N hk⟩

end ComplexGeometry
