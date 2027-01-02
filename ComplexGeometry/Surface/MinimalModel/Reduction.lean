module

import ComplexGeometry.Surface.MinimalModel.Invariants
public import ComplexGeometry.Manifold.Canonical.Ring.RingPullback
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Surface.MinimalModel.Existence
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownLength
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Reduction to a minimal surface with the numerical and canonical invariants
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]

variable [CompactSpace X]

namespace MinimalModel

variable (M : MinimalModel E X)

theorem firstBettiNumber_eq :
    firstBettiNumber X = firstBettiNumber M.Space :=
  M.sequence.bettiNumbers.1

theorem bettiNumber_two :
    bettiNumber X 2 = bettiNumber M.Space 2 + M.steps :=
  M.sequence.bettiNumbers.2

theorem steps_le : M.steps ≤ (bettiNumber X 2).toNat := M.sequence.length_le

theorem steps_eq :
    (bettiNumber X 2).toNat = (bettiNumber M.Space 2).toNat + M.steps :=
  M.sequence.length_eq

theorem minimal_iff_bettiNumber_eq :
    IsMinimalSurface E X ↔ bettiNumber X 2 = bettiNumber M.Space 2 := by
  rw [M.minimal_iff_steps_eq_zero]
  refine ⟨fun h ↦ by rw [M.bettiNumber_two,h,Nat.cast_zero,add_zero],fun h ↦ ?_⟩
  have hm := M.steps_eq
  rw [h] at hm
  omega

end MinimalModel

/-- The projection is the composite of the indicated number of point
blow-downs. The target and sequence are fields of the same model. -/
theorem exists_minimalModel [FiniteDimensional ℂ E] (hd : Module.finrank ℂ E = 2) :
    ∃ M : MinimalModel E X, IsMinimalSurface E M.Space ∧
      IsModificationOffFinite E M.projection ∧
      firstBettiNumber X = firstBettiNumber M.Space ∧
      bettiNumber X 2 = bettiNumber M.Space 2 + M.steps ∧
      M.steps ≤ (bettiNumber X 2).toNat ∧
      Bijective (canonicalRingPullback M.holomorphic) ∧
      (∀ n : ℕ, Bijective (pluricanonicalPullback M.holomorphic n)) ∧
      (∀ n : ℕ, plurigenus E X n = plurigenus E M.Space n) ∧
      kodairaDimension E X = kodairaDimension E M.Space := by
  obtain ⟨M⟩ := nonempty_minimalModel (X := X) hd
  exact ⟨M,M.minimal,M.isModificationOffFinite,M.firstBettiNumber_eq,M.bettiNumber_two,
    M.steps_le,M.canonicalRingPullback_bijective,M.pluricanonicalPullback_bijective,
    M.plurigenus_eq,M.kodairaDimension_eq⟩

end ComplexGeometry
