module

import ComplexGeometry.Surface.AlgebraicDimension.TwistedLower
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# Quadratic growth along every fixed twist of a positive effective divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {s t : L.sections}
variable (d : finrank ℂ E = 2) {κ : Type*} (B : LineCocycle E M κ)

private theorem eventual_quadratic {a : ℤ} (ha : 0 < a) (b c : ℤ) :
    ∀ᶠ n : ℕ in atTop, (n : ℤ) ^ 2 ≤ 2 * (a * (n : ℤ) ^ 2 + b * n - c) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (|b| + |c|) + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hl : 2 * (|b| + |c|) + 1 < (n : ℤ) := hN.trans_le (by exact_mod_cast hn)
  have hn' : 1 ≤ (n : ℤ) := by linarith [abs_nonneg b, abs_nonneg c]
  have hb : (n : ℤ) ^ 2 ≤ a * (n : ℤ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ha
  nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le b) (Int.natCast_nonneg n),
    le_mul_of_one_le_left (abs_nonneg c) hn', le_abs_self c,
    mul_le_mul_of_nonneg_right hl.le (Int.natCast_nonneg n)]

theorem eventually_quadratic_twist (hs : Dense {x | s.val x ≠ 0})
    (hp : 0 < L.intersectionNumber d L) :
    ∀ᶠ n : ℕ in atTop, (n : ℤ) ^ 2 ≤
      4 * (finrank ℂ (B.tensor (L.power n)).sections : ℤ) := by
  filter_upwards [eventual_quadratic hp
    (2 * B.intersectionNumber d L - (canonicalLine E M).intersectionNumber d L)
    (2 * finrank ℂ (B.cohomology 1))] with n hn
  linarith only [hn, finrank_twist_power_lower d B hs n]

theorem eventually_nonzero_twist (hs : Dense {x | s.val x ≠ 0})
    (hp : 0 < L.intersectionNumber d L) :
    ∀ᶠ n : ℕ in atTop, ∃ t : (B.tensor (L.power n)).sections, t ≠ 0 := by
  filter_upwards [eventually_quadratic_twist d B hs hp, eventually_gt_atTop 0] with n hn hn'
  have hh : 0 < finrank ℂ (B.tensor (L.power n)).sections := by
    have : 0 < (n : ℤ) ^ 2 := by positivity
    omega
  have := nontrivial_of_finrank_pos hh
  exact exists_ne 0

end ComplexGeometry.LineCocycle
