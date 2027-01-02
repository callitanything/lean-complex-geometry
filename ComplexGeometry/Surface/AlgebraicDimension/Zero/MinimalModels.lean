module

import ComplexGeometry.Manifold.Meromorphic.Pullback
import ComplexGeometry.Manifold.Canonical.Ring.AlgebraicDimensionZero
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.MinimalModel.Basic
import ComplexGeometry.Surface.MinimalModel.Existence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Algebraic dimension zero passes to every minimal model
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X]

theorem IsBlowdownSequence.algebraicDimension_eq_zero {Y : Type}
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y] [ConnectedSpace Y]
    {p : X → Y} {n : ℕ} (h : IsBlowdownSequence E n p) (ha : algebraicDimension E X = 0) :
    algebraicDimension E Y = 0 :=
  nonpos_iff_eq_zero.mp ((algebraicDimension_le_of_surjective h.holomorphic h.surjective).trans ha.le)

theorem MinimalModel.algebraicDimension_eq_zero (M : MinimalModel E X)
    (ha : algebraicDimension E X = 0) : algebraicDimension E M.Space = 0 :=
  M.sequence.algebraicDimension_eq_zero ha

/-- The reduction can use any sequence to a minimal surface. -/
theorem minimal_models_of_algebraicDimension_zero [CompactSpace X] (d : finrank ℂ E = 2)
    (ha : algebraicDimension E X = 0) :
    Nonempty (MinimalModel E X) ∧ ∀ M : MinimalModel E X,
      algebraicDimension E M.Space = 0 ∧ kodairaDimension E M.Space ≤ 0 :=
  ⟨nonempty_minimalModel d,fun M ↦
    ⟨M.algebraicDimension_eq_zero ha,kodairaDimension_le_zero_of_algebraicDimension_zero
      (M.algebraicDimension_eq_zero ha)⟩⟩

end ComplexGeometry
