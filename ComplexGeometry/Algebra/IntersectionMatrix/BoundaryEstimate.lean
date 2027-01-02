module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# An explicit error bound on the negative side of the isotropic ray
-/

@[expose] public noncomputable section

namespace ComplexGeometry.BinaryIntersection

variable {a b c r n m : ℝ}

theorem square_eq_offset_mul (hz : a + 2 * b * r + c * r ^ 2 = 0) (n m : ℝ) :
    n * (a * n + b * m) + m * (b * n + c * m) =
      (m - n * r) * (b * n + c * m + n * (b + c * r)) := by
  calc
    _ = (m - n * r) * (b * n + c * m + n * (b + c * r)) +
        n ^ 2 * (a + 2 * b * r + c * r ^ 2) := by ring
    _ = _ := by rw [hz, mul_zero, add_zero]

/-- The same fixed error bound works for any prescribed lower bound
on the quadratic term in the surface Riemann–Roch formula. -/
theorem boundary_estimate (hb : b < 0) (hz : a + 2 * b * r + c * r ^ 2 = 0) (T : ℝ)
    (hu : -b < n * (a + b * r)) (hv : 2 * (|c| + |T|) < n * (-(b + c * r)))
    (he : 0 ≤ m - n * r) (hl : m - n * r < 1 / 4) :
    0 < a * n + b * m ∧ b * n + c * m < 0 ∧
      n * (a * n + b * m) + m * (b * n + c * m) ≤ 0 ∧
      T < n * (a * n + b * m) + m * (b * n + c * m) - (b * n + c * m) := by
  have le : m - n * r ≤ 1 := by linarith only [hl]
  have ha : 0 < a * n + b * m := by
    linarith only [hu, mul_le_mul_of_nonpos_left le hb.le]
  have h : c * (m - n * r) ≤ |c| :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) he).trans
      (mul_le_of_le_one_right (abs_nonneg c) le)
  have hc : b * n + c * m < 0 := by
    linarith only [h,hv,abs_nonneg c,abs_nonneg T]
  have hs : b * n + c * m + n * (b + c * r) < 0 := by
    linarith only [hc,hv,abs_nonneg c,abs_nonneg T]
  rw [square_eq_offset_mul hz n m]
  refine ⟨ha,hc,mul_nonpos_of_nonneg_of_nonpos he hs.le,?_⟩
  linarith only [mul_lt_mul_of_neg_right hl hs,hv,h,le_abs_self T,abs_nonneg c]

end ComplexGeometry.BinaryIntersection
