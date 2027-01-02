module

import ComplexGeometry.Surface.MinimalModel.FactorDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.MinimalModel.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The unique comparison in algebraic dimension at most one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) (N : MinimalModel E X)

theorem existsUnique_factor_of_algebraicDimension_le_one
    (ha : algebraicDimension E X ≤ 1)
    {Z : Type} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z]
    {n : ℕ} {q : X → Z} (hq : IsBlowdownSequence E n q) :
    n ≤ M.steps ∧ ∃! r : Z → M.Space,
      IsBlowdownSequence E (M.steps - n) r ∧ r ∘ q = M.projection :=
  M.sequence.existsUnique_factor_of_algebraicDimension_le_one M.minimal ha hq

theorem comparison_of_algebraicDimension_le_one
    (ha : algebraicDimension E X ≤ 1) :
    M.steps = N.steps ∧
    ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space,
      ∀ x, φ (M.projection x) = N.projection x :=
  M.sequence.comparison_of_algebraicDimension_le_one M.minimal ha N.sequence N.minimal

theorem projection_eq_iff_of_algebraicDimension_le_one
    (ha : algebraicDimension E X ≤ 1) (x y : X) :
    M.projection x = M.projection y ↔ N.projection x = N.projection y := by
  obtain ⟨φ,hφ,_⟩ := (M.comparison_of_algebraicDimension_le_one N ha).2
  rw [← hφ x,← hφ y]
  exact ⟨congrArg φ,fun h ↦ φ.injective h⟩

end ComplexGeometry.MinimalModel
