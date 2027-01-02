module

public import ComplexGeometry.Analysis.Lattice.Sum.InversePowers
public import Mathlib.Analysis.Complex.Norm
public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair

/-!
# Comparison with a fixed square period lattice
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry



/-- The complex point with the specified Gaussian integer coordinates. -/
def squarePeriod (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + z.2 * Complex.I

@[simp] theorem squarePeriod_zero : squarePeriod 0 = 0 := by simp [squarePeriod]

@[simp] theorem squarePeriod_eq_zero {z : ℤ × ℤ} : squarePeriod z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_,by rintro rfl; exact squarePeriod_zero⟩
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [squarePeriod] at hr hi
  exact Prod.ext hr hi

theorem norm_squarePeriod_le (z : ℤ × ℤ) :
    ‖squarePeriod z‖ ≤ |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
  simpa [squarePeriod] using Complex.norm_le_abs_re_add_abs_im (squarePeriod z)

theorem summable_norm_squarePeriod {k : ℕ} (hk : 2 < k) :
    Summable (fun z : ℤ × ℤ ↦ ‖squarePeriod z‖⁻¹ ^ k) := by
  let P := normalizedPeriodPair (τ := Complex.I) (by simp)
  simpa only [P,normalizedPeriodPair,mul_one,squarePeriod] using summable_pair_norm P hk

theorem norm_inverse_power_le {x y : ℂ} {A : ℝ} (hA : 0 ≤ A)
    (h : ‖y‖ ≤ A * ‖x‖) (hz : y = 0 → x = 0) (k : ℕ) :
    ‖(x ^ k)⁻¹‖ ≤ A ^ k * ‖y‖⁻¹ ^ k := by
  rw [norm_inv,norm_pow,← inv_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  by_cases hx : x = 0
  · rw [hx,norm_zero,inv_zero]
    positivity
  have hy : y ≠ 0 := mt hz hx
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy),
    one_mul]
  exact h

end ComplexGeometry
