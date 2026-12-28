module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Compatibility of the fourth and sixth weights
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

variable {x y u v : ℂ}

theorem weighted_zeros (hxy : x ≠ 0 ∨ y ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0)
    (h : x ^ 3 * v ^ 2 = u ^ 3 * y ^ 2) :
    (u = 0 ↔ x = 0) ∧ (v = 0 ↔ y = 0) := by
  have he : (x = 0 ∨ v = 0) ↔ (u = 0 ∨ y = 0) := by
    simpa using (show x ^ 3 * v ^ 2 = 0 ↔ u ^ 3 * y ^ 2 = 0 by rw [h])
  tauto

/-- In the case of four nonzero coordinates the ratio of the weights
determines the square of the scale. -/
theorem powers_of_weight_ratio (hx : x ≠ 0) (hy : y ≠ 0) (hv : v ≠ 0)
    (h : x ^ 3 * v ^ 2 = u ^ 3 * y ^ 2) {a : ℂ}
    (ha : a ^ 2 = u * y / (v * x)) : a ^ 4 * u = x ∧ a ^ 6 * v = y := by
  rw [show a ^ 4 = (a ^ 2) ^ 2 by ring,show a ^ 6 = (a ^ 2) ^ 3 by ring,ha]
  constructor
  · field_simp
    linear_combination -h
  · field_simp
    linear_combination -h

end ComplexGeometry
