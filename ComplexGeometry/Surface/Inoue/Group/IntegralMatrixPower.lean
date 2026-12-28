module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Keeping the eigenvectors when passing to a power of an integral matrix
-/

public section

open Matrix

namespace ComplexGeometry

theorem integral_matrix_pow_eigen {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (M : Matrix ι ι ℤ) {a : K} (u : ι → K) (he : ∀ i, ∑ j, (M i j : K) * u j = a * u i)
    (n : ℕ) (i : ι) :
    ∑ j, ((M ^ n) i j : K) * u j = a ^ n * u i := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih]
    simp_rw [mul_left_comm (_ : K) (a ^ n)]
    rw [← Finset.mul_sum, he, mul_left_comm]

end ComplexGeometry
