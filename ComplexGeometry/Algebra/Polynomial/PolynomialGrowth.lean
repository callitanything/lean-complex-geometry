module

public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

/-!
# A finite witness for a strict polynomial growth inequality
-/

public section

namespace ComplexGeometry

theorem exists_gt_polynomial_bound (d C D : ℕ) :
    ∃ n : ℕ, 0 < n ∧ C * (n * D + 1) ^ (d + 1) < n ^ (d + 2) := by
  let n := C * (D + 1) ^ (d + 1) + 1
  have hn : 0 < n := by simp [n]
  refine ⟨n, hn, ?_⟩
  have hb : n * D + 1 ≤ n * (D + 1) := by
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  have hpow := Nat.pow_le_pow_left hb (d + 1)
  have hlarge : C * (D + 1) ^ (d + 1) < n := by
    exact Nat.lt_succ_self _
  calc
    C * (n * D + 1) ^ (d + 1) ≤ C * (n * (D + 1)) ^ (d + 1) :=
      Nat.mul_le_mul_left C hpow
    _ = (C * (D + 1) ^ (d + 1)) * n ^ (d + 1) := by rw [mul_pow]; ring
    _ < n * n ^ (d + 1) := Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hn _)
    _ = n ^ (d + 2) := by rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]; ring

end ComplexGeometry
