module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalCover
import ComplexGeometry.LineBundle.Root.Cover.BettiCover
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.Basic
public import Mathlib.Topology.Covering.Deck
import ComplexGeometry.Manifold.Meromorphic.CoverDimension
import ComplexGeometry.Surface.Kodaira.Secondary.CoverBettiExclusions

/-!
# Cyclic covers of surfaces of algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- The cyclic cover obtained from an integral character has the same
algebraic dimension. Its irregularity and first Betti number do not
decrease, and its holomorphic Euler characteristic scales by the degree. -/
theorem exists_euler_cover_of_algebraicDimension_zero
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hb : 0 < firstBettiNumber X) {n : ℕ} (hn : 0 < n) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = n) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicCohomology E Y 1) ∧
      structureEulerChar E Y = n * structureEulerChar E X := by
  obtain ⟨Y,t,c,m,k,p,hC,hT,hcov,hs,hp,hcard,hcyc,_,he⟩ :=
    exists_cyclic_cover_euler_of_firstBettiNumber_pos E hb hn
  exact ⟨Y,t,c,m,k,p,⟨m,hT,hC,k,d⟩,hcov,hs,hp,hcard,hcyc,
    (algebraicDimension_eq_of_compact_localDiffeomorph hp).trans ha,
    firstBettiNumber_le_of_compact_localDiffeomorph hp,
    irregularity_le_of_compact_localDiffeomorph hp,he⟩

end ComplexGeometry
