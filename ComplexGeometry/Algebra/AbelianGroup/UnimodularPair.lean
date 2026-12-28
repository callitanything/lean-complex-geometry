module

public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Tactic.Ring

/-!
# A pair of integral columns of determinant one
-/

public section

open Function

namespace ComplexGeometry

theorem isIntegerBasisPair_of_det_one {a b c d : ℤ} (h : a * d - b * c = 1) :
    IsIntegerBasisPair (a, b) (c, d) := by
  let f : ℤ × ℤ → ℤ × ℤ := fun x ↦ x.1 • (a, b) + x.2 • (c, d)
  let g : ℤ × ℤ → ℤ × ℤ := fun x ↦ (d * x.1 - c * x.2, -b * x.1 + a * x.2)
  have hl : LeftInverse g f := by
    intro x
    apply Prod.ext
    · change d * (x.1 * a + x.2 * c) - c * (x.1 * b + x.2 * d) = x.1
      calc
        _ = x.1 * (a * d - b * c) := by ring
        _ = x.1 := by rw [h, mul_one]
    · change -b * (x.1 * a + x.2 * c) + a * (x.1 * b + x.2 * d) = x.2
      calc
        _ = x.2 * (a * d - b * c) := by ring
        _ = x.2 := by rw [h, mul_one]
  have hr : RightInverse g f := by
    intro x
    apply Prod.ext
    · change (d * x.1 - c * x.2) * a + (-b * x.1 + a * x.2) * c = x.1
      calc
        _ = x.1 * (a * d - b * c) := by ring
        _ = x.1 := by rw [h, mul_one]
    · change (d * x.1 - c * x.2) * b + (-b * x.1 + a * x.2) * d = x.2
      calc
        _ = x.2 * (a * d - b * c) := by ring
        _ = x.2 := by rw [h, mul_one]
  exact ⟨hl.injective, hr.surjective⟩

end ComplexGeometry
