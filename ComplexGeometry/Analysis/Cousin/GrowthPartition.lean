module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ComplexGeometry.Analysis.Cousin.CauchyGrowth

/-!
# A smooth splitting for polynomial growth on the affine line

The two multipliers recover the data after multiplication of the second
part by the coordinate to the prescribed power. Their weighted norms are
bounded by one in every degree.
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

def weight (z : ℂ) : ℝ := max 1 ‖z‖

theorem one_le_weight (z : ℂ) : 1 ≤ weight z := le_max_left _ _

theorem norm_le_weight (z : ℂ) : ‖z‖ ≤ weight z := le_max_right _ _

theorem weight_pos (z : ℂ) : 0 < weight z := one_pos.trans_le (one_le_weight z)

theorem weight_pow (z : ℂ) (n : ℕ) : weight z ^ n = max 1 ‖z ^ n‖ := by
  rw [norm_pow]
  rcases le_total 1 ‖z‖ with h | h
  · rw [weight, max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [weight, max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg _) h), one_pow]

def low (x : ℂ) : ℂ := 1 / (1 + x * conj x)

def high (x : ℂ) : ℂ := conj x / (1 + x * conj x)

private theorem norm_denom (x : ℂ) : ‖1 + x * conj x‖ = 1 + ‖x‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.norm_of_nonneg (by positivity)

private theorem denom_ne (x : ℂ) : 1 + x * conj x ≠ 0 := by
  rw [← norm_pos_iff, norm_denom]
  positivity

theorem contDiff_low : ContDiff ℝ ∞ low := by
  have h : ContDiff ℝ ∞ (fun x : ℂ ↦ conj x) := Complex.conjCLE.contDiff
  unfold low
  simp only [one_div]
  exact (contDiff_const.add (contDiff_id.mul h)).inv denom_ne

theorem contDiff_high : ContDiff ℝ ∞ high := by
  have h : ContDiff ℝ ∞ (fun x : ℂ ↦ conj x) := Complex.conjCLE.contDiff
  unfold high
  simp only [div_eq_mul_inv]
  exact h.mul ((contDiff_const.add (contDiff_id.mul h)).inv denom_ne)

theorem low_add_high (x : ℂ) : low x + x * high x = 1 := by
  rw [low, high, ← mul_div_assoc, ← add_div, div_self (denom_ne x)]

theorem norm_low (x : ℂ) : ‖low x‖ * max 1 ‖x‖ ≤ 1 := by
  rw [low, norm_div, norm_one, norm_denom, div_mul_eq_mul_div, one_mul,
    div_le_one (by positivity)]
  exact max_le (by simp) (by nlinarith [sq_nonneg (‖x‖ - 1)])

theorem norm_high (x : ℂ) : ‖high x‖ * max 1 ‖x‖ ≤ 1 := by
  rw [high, norm_div, Complex.norm_conj, norm_denom, div_mul_eq_mul_div,
    div_le_one (by positivity), mul_max_of_nonneg _ _ (norm_nonneg _)]
  exact max_le (by nlinarith [sq_nonneg (‖x‖ - 1)]) (by nlinarith)

end ComplexGeometry.ProjectiveGrowth
