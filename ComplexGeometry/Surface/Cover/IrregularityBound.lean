module

import ComplexGeometry.Surface.Cover.Betti
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Topology.CompactHomology

/-!
# Topological bounds from irregularity under a double cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → M}

omit [ConnectedSpace M] in
theorem firstBetti_bound_of_double_irregularity (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (he : (finrank ℂ (holomorphicCohomology E Y 1) : ℤ) - 1 =
      2 * (finrank ℂ (holomorphicCohomology E M 1) - 1 : ℤ)) :
    (firstBettiNumber Y).toNat ≤ 2 * (firstBettiNumber M).toNat := by
  have hl := firstBetti_le_twice_irregularity E Y
  rw [bettiNumber_eq_finrank_rationalCohomology_compact E Y] at hl
  rw [firstBettiNumber,bettiNumber_eq_finrank_rationalCohomology_compact E M] at hq
  simp only [firstBettiNumber,bettiNumber_eq_finrank_rationalCohomology_compact E,ENat.toNat_natCast]
  norm_cast at hq hl
  omega

theorem secondBetti_bound_of_double_irregularity (d : finrank ℂ E = 2)
    (hp : IsCoveringMap p) (hc : ∀ x, Nat.card {y : Y // p y = x} = 2) (hb : bettiNumber M 2 = 1)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (he : (finrank ℂ (holomorphicCohomology E Y 1) : ℤ) - 1 =
      2 * (finrank ℂ (holomorphicCohomology E M 1) - 1 : ℤ)) :
    (bettiNumber Y 2).toNat ≤ 4 :=
  second_betti_le_four_of_double_cover d hp hc hb
    (firstBetti_bound_of_double_irregularity hq he)

end ComplexGeometry
