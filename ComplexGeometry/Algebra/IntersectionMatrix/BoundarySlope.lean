module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The first isotropic ray of a binary intersection form
-/

@[expose] public noncomputable section

namespace ComplexGeometry.BinaryIntersection

variable {a b c : ℝ}

/-- Start at a positive vector and move in a direction of negative pairing.
This choice of denominator also treats the case of isotropic direction. -/
theorem exists_boundary_slope (ha : 0 < a) (hb : b < 0) (hd : a * c < b ^ 2) :
    ∃ r : ℝ, 0 < r ∧ a + 2 * b * r + c * r ^ 2 = 0 ∧
      0 < a + b * r ∧ b + c * r < 0 := by
  let s := Real.sqrt (b ^ 2 - a * c)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hd)
  have he : s ^ 2 = b ^ 2 - a * c := Real.sq_sqrt (sub_pos.mpr hd).le
  let r := a / (s - b)
  have hp := sub_pos.mpr (hb.trans hs)
  have hr : 0 < r := div_pos ha hp
  have ht : r * (s - b) = a := div_mul_cancel₀ _ hp.ne'
  have hu : b + c * r = -s := by
    apply mul_right_cancel₀ hp.ne'
    calc
      (b + c * r) * (s - b) = b * (s - b) + c * (r * (s - b)) := by ring
      _ = -s * (s - b) := by rw [ht]; linarith only [he]
  have hv : a + b * r = r * s := by linarith only [ht]
  refine ⟨r,hr,?_,(mul_pos hr hs).trans_eq hv.symm,hu.trans_lt (neg_neg_of_pos hs)⟩
  calc
    a + 2 * b * r + c * r ^ 2 = a + b * r + r * (b + c * r) := by ring
    _ = 0 := by rw [hv,hu]; ring

end ComplexGeometry.BinaryIntersection
