module

import ComplexGeometry.Topology.Betti.BettiDuality
public import ComplexGeometry.Topology.Betti.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological

/-!
# Betti numbers of a closed oriented four-manifold

The finite CW hypothesis will follow from the manifold structure in
applications to compact complex surfaces.
-/

public section

open TauCeti CategoryTheory AlgebraicTopology Module
open scoped ENat

namespace ComplexGeometry

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [CompactSpace M]
  [FiniteCWType M] [ConnectedSpace M] (o : HomologicalOrientation M E 4)
  (hn : finrank ℝ E = 4)

include o hn


theorem eulerChar_eq_bettiNumbers_four :
    eulerChar M = 2 - 2 * ((firstBettiNumber M).toNat : ℤ) +
      ((bettiNumber M 2).toNat : ℤ) := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have h₀ : finrank ℚ (RationalHomology M 0) = 1 :=
    finrank_singularHomology₀_eq_one (k := ℚ) (TopCat.of M)
  have h₃ := finrank_rationalHomology_dual o hn (p := 3) (q := 1) rfl
  have h₄ := finrank_rationalHomology_dual o hn (p := 4) (q := 0) rfl
  rw [eulerChar_eq_sum_range_finrank_singularHomology (E := E) M ℚ, hn]
  change (∑ i ∈ Finset.range 5, (-1 : ℤ) ^ i * finrank ℚ (RationalHomology M i)) =
    2 - 2 * ((bettiNumber M 1).toNat : ℤ) + ((bettiNumber M 2).toNat : ℤ)
  simp [Finset.sum_range_succ, h₃, h₄, h₀, bettiNumber_finiteCW]
  ring

theorem eulerChar_eq_zero_iff_four :
    eulerChar M = 0 ↔ bettiNumber M 2 + 2 = 2 * firstBettiNumber M := by
  change eulerChar M = 0 ↔ bettiNumber M 2 + 2 = 2 * bettiNumber M 1
  rw [eulerChar_eq_bettiNumbers_four o hn, show firstBettiNumber M = bettiNumber M 1 by rfl,
    bettiNumber_finiteCW, bettiNumber_finiteCW]
  simp only [ENat.toNat_natCast]
  conv_rhs => norm_cast
  omega

theorem bettiNumbers_of_eulerChar_eq_zero_four (h : eulerChar M = 0) :
    1 ≤ firstBettiNumber M ∧ Even (bettiNumber M 2) ∧
      (bettiNumber M 2 = 0 ↔ firstBettiNumber M = 1) := by
  have hh := (eulerChar_eq_zero_iff_four o hn).mp h
  rw [show firstBettiNumber M = bettiNumber M 1 by rfl,
    bettiNumber_finiteCW, bettiNumber_finiteCW] at hh ⊢
  norm_cast at hh
  refine ⟨?_, ?_, ?_⟩
  · norm_cast
    omega
  · have h' : Even (finrank ℚ (RationalHomology M 2)) :=
      ⟨finrank ℚ (RationalHomology M 1) - 1, by omega⟩
    exact h'.map (Nat.castRingHom ℕ∞)
  · norm_cast
    omega

end ComplexGeometry
