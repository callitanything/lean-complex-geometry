module

import ComplexGeometry.Algebra.Affine.FixedPoint
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Determinant

/-!
# Rigidity of the linear part of a free volume-preserving action

An affine map of a complex plane without a fixed point has eigenvalue one.
If its determinant is one and its linear part has only finitely many powers,
that linear part must be the identity.
-/

public section

open Module

namespace ComplexGeometry

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem linearPart_eq_one_of_no_fixed_point (hE : finrank ℂ E = 2)
    (A : E →ₗ[ℂ] E) (b : E) (hf : ∀ x : E, A x + b ≠ x)
    (hdet : LinearMap.det A = 1) {i j : ℕ} (hij : i ≠ j) (hp : A ^ i = A ^ j) :
    A = 1 := by
  classical
  let e := finBasisOfFinrankEq ℂ E hE
  let M : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix e e A
  have ht := trace_eq_one_add_det_of_no_fixed_point hE A b hf
  rw [hdet] at ht
  have ht' : M 0 0 + M 1 1 - 2 = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace_fin_two] at ht
    linear_combination ht
  have hd' : M 0 0 * M 1 1 - M 0 1 * M 1 0 - 1 = 0 := by
    rw [← LinearMap.det_toMatrix e, Matrix.det_fin_two] at hdet
    linear_combination hdet
  have hs : (M - 1) ^ 2 = 0 := by
    ext a c
    fin_cases a <;> fin_cases c <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply] <;>
      first
      | linear_combination M 0 0 * ht' - hd'
      | linear_combination M 0 1 * ht'
      | linear_combination M 1 0 * ht'
      | linear_combination M 1 1 * ht' - hd'
  have hNM : (M - 1) * M = M - 1 := by
    calc
      (M - 1) * M = (M - 1) * ((M - 1) + 1) := by congr 1; abel
      _ = M - 1 := by rw [mul_add, mul_one, ← pow_two, hs, zero_add]
  have hlin (k : ℕ) : M ^ k = 1 + k • (M - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, add_mul, one_mul, nsmul_eq_mul, mul_assoc, hNM, succ_nsmul]
      rw [nsmul_eq_mul]
      abel
  have hm : M ^ i = M ^ j := by
    simpa only [M, LinearMap.toMatrix_pow] using congrArg (LinearMap.toMatrix e e) hp
  rw [hlin, hlin] at hm
  have hmul : i • (M - 1) = j • (M - 1) := add_left_cancel hm
  have hdiff : ((i : ℂ) - j) • (M - 1) = 0 := by
    rw [sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hmul, sub_self]
  have hne : (i : ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have hM : M = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hne)
  apply (LinearMap.toMatrix e e).injective
  simpa [M] using hM

end ComplexGeometry
