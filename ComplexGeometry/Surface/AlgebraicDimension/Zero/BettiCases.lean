module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.TripleCoverBetti
import ComplexGeometry.Surface.AlgebraicDimension.Zero.EulerZero
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.Basic
public import Mathlib.Topology.Covering.Deck
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
import ComplexGeometry.LineBundle.Meromorphic.AlgebraicDimensionZero

/-!
# Betti numbers and geometric genus in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- Assuming the three numerical comparisons on the surface itself,
any additional numerical case produces a specific connected triple
cover failing one of the comparisons. Minimality is not required. -/
theorem betti_cases_or_triple_cover_obstruction
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i))
    (ht : finrank ℂ (holomorphicCohomology E X 2) = finrank ℂ (canonicalLine E X).sections)
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    (firstBettiNumber X = 0 ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧
      finrank ℂ (canonicalLine E X).sections ≤ 1 ∧
      structureEulerChar E X = 1 + (finrank ℂ (canonicalLine E X).sections : ℤ)) ∨
    (structureEulerChar E X = 0 ∧
      (firstBettiNumber X = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
        finrank ℂ (canonicalLine E X).sections = 0 ∨
       (firstBettiNumber X = 3 ∨ firstBettiNumber X = 4) ∧
        finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ finrank ℂ (canonicalLine E X).sections = 1)) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 3) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicCohomology E Y 1) ∧
      structureEulerChar E Y = 3 * structureEulerChar E X ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (canonicalLine E Y).sections < finrank ℂ (holomorphicCohomology E Y 2) ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞)) := by
  by_cases h : firstBettiNumber X = 0
  · have hq := (irregularity_zero_iff_of_betti_bound hb).mpr h
    refine Or.inl ⟨h,hq,(canonicalLine E X).finrank_sections_le_one_of_algebraicDimension_zero ha,?_⟩
    rw [structureEulerChar_three_terms hv,ht,hq]
    simp
  right
  by_cases he : structureEulerChar E X = 0
  · exact Or.inl ⟨he,betti_cases_of_structureEulerChar_eq_zero ha he hv ht hb⟩
  exact Or.inr (exists_triple_cover_betti_obstruction d ha (pos_iff_ne_zero.mpr h) he)

end ComplexGeometry
