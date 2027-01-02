module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.Irregularity
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
import ComplexGeometry.LineBundle.Meromorphic.AlgebraicDimensionZero
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound

/-!
# The two numerical alternatives at zero holomorphic Euler characteristic
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

theorem irregularity_zero_iff_of_betti_bound
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    finrank ℂ (holomorphicCohomology E X 1) = 0 ↔ firstBettiNumber X = 0 := by
  constructor
  · intro h
    have hh := firstBetti_le_twice_irregularity E X
    simpa only [h,mul_zero,Nat.cast_zero,nonpos_iff_eq_zero] using hh
  · intro h
    rw [h,zero_add] at hb
    have he : 2 * finrank ℂ (holomorphicCohomology E X 1) ≤ 1 := by exact_mod_cast hb
    omega

theorem firstBettiNumber_three_or_four_of_irregularity_two
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    firstBettiNumber X = 3 ∨ firstBettiNumber X = 4 := by
  have hu := firstBetti_le_twice_irregularity E X
  rw [hq] at hb hu
  norm_num at hb hu
  have hl : 3 ≤ firstBettiNumber X := by
    by_contra! h
    have he : firstBettiNumber X + 1 ≤ 3 := Order.add_one_le_of_lt h
    exact (by norm_num : ¬ (4 : ℕ∞) ≤ 3) (hb.trans he)
  rcases hl.eq_or_lt with h|h
  · exact Or.inl h.symm
  · exact Or.inr (hu.antisymm (Order.add_one_le_of_lt h))

theorem betti_cases_of_structureEulerChar_eq_zero
    (ha : algebraicDimension E X = 0) (he : structureEulerChar E X = 0)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i))
    (ht : finrank ℂ (holomorphicCohomology E X 2) = finrank ℂ (canonicalLine E X).sections)
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    (firstBettiNumber X = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      finrank ℂ (canonicalLine E X).sections = 0) ∨
    ((firstBettiNumber X = 3 ∨ firstBettiNumber X = 4) ∧
      finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ finrank ℂ (canonicalLine E X).sections = 1) := by
  rw [structureEulerChar_three_terms hv,ht] at he
  have hg := (canonicalLine E X).finrank_sections_le_one_of_algebraicDimension_zero ha
  rcases Nat.eq_zero_or_pos (finrank ℂ (canonicalLine E X).sections) with h|h
  · have hq : finrank ℂ (holomorphicCohomology E X 1) = 1 := by omega
    have hu := firstBettiNumber_le_one_of_irregularity_le_one ha hq.le
    have hl : 0 < firstBettiNumber X := pos_iff_ne_zero.mpr
      (fun e ↦ (by omega : finrank ℂ (holomorphicCohomology E X 1) ≠ 0)
        ((irregularity_zero_iff_of_betti_bound hb).mpr e))
    exact Or.inl ⟨hu.antisymm (by simpa using Order.add_one_le_of_lt hl), hq,h⟩
  · have hq : finrank ℂ (holomorphicCohomology E X 1) = 2 := by omega
    exact Or.inr ⟨firstBettiNumber_three_or_four_of_irregularity_two hb hq,hq,by omega⟩

end ComplexGeometry
