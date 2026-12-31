module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section

/-!
# The second and third power sums

Newton's identities hold for any number of variables. The elementary symmetric functions
above the number of variables are zero, so small numbers need no separate case.
-/

namespace IndexInterop

open MvPolynomial

variable {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A)

theorem psum_two (R : Type*) [CommRing R] : psum (Fin r) R 2 =
    esymm (Fin r) R 1 ^ 2 - 2 * esymm (Fin r) R 2 := by
  have h := mul_esymm_eq_sum (Fin r) R 2
  have hf : (Finset.antidiagonal 2).filter (fun a : ℕ × ℕ ↦ a.1 < 2) = {(0, 2), (1, 1)} := by
    decide
  rw [hf, Finset.sum_pair (by decide)] at h
  simp only [esymm_zero, psum_one, ← esymm_one] at h
  push_cast at h
  linear_combination h

theorem psum_three (R : Type*) [CommRing R] : psum (Fin r) R 3 =
    esymm (Fin r) R 1 ^ 3 - 3 * esymm (Fin r) R 1 * esymm (Fin r) R 2 +
      3 * esymm (Fin r) R 3 := by
  have h := mul_esymm_eq_sum (Fin r) R 3
  have hf : (Finset.antidiagonal 3).filter (fun a : ℕ × ℕ ↦ a.1 < 3) =
      {(0, 3), (1, 2), (2, 1)} := by
    decide
  rw [hf, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  simp only [esymm_zero, psum_one, ← esymm_one, psum_two] at h
  push_cast at h
  linear_combination -h

theorem sum_sq_eq : ∑ i, x i ^ 2 = (Finset.univ.val.map x).esymm 1 ^ 2 -
    2 * (Finset.univ.val.map x).esymm 2 := by
  have h := congrArg (aeval x) (psum_two (r := r) ℤ)
  simpa only [psum, map_sum, map_pow, aeval_X, map_sub, map_mul, map_ofNat,
    aeval_esymm_eq_multiset_esymm] using h

theorem sum_cube_eq : ∑ i, x i ^ 3 = (Finset.univ.val.map x).esymm 1 ^ 3 -
    3 * (Finset.univ.val.map x).esymm 1 * (Finset.univ.val.map x).esymm 2 +
      3 * (Finset.univ.val.map x).esymm 3 := by
  have h := congrArg (aeval x) (psum_three (r := r) ℤ)
  simpa only [psum, map_sum, map_pow, aeval_X, map_sub, map_add, map_mul, map_ofNat,
    aeval_esymm_eq_multiset_esymm] using h

/-- Clear the denominator `2!`. -/
theorem two_mul_inv_factorial_smul [Algebra ℚ A] (a : A) :
    2 * (((Nat.factorial 2 : ℕ) : ℚ)⁻¹ • a) = a := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
  norm_num [Nat.factorial]

/-- Clear the denominator `3!`. -/
theorem six_mul_inv_factorial_smul [Algebra ℚ A] (a : A) :
    6 * (((Nat.factorial 3 : ℕ) : ℚ)⁻¹ • a) = a := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℚ A) 6, ← map_mul]
  norm_num [Nat.factorial]

end IndexInterop
