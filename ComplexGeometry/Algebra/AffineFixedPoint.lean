module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.LinearCombination

/-!
# The trace of a fixed-point-free affine transformation in dimension two

If the linear part had no eigenvalue one, the fixed point equation would
be solvable. The elementary two-dimensional determinant formula gives
the trace as one plus the determinant.
-/

public section

open Module

namespace ComplexGeometry

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem det_id_sub_eq_zero_of_no_fixed_point (A : E →ₗ[K] E) (b : E)
    (hf : ∀ x : E, A x + b ≠ x) : LinearMap.det (LinearMap.id - A) = 0 := by
  by_contra h
  obtain ⟨x, hx⟩ := (LinearMap.equivOfDetNeZero _ h).surjective b
  change x - A x = b at hx
  exact hf x (by rw [← hx, add_sub_cancel])

theorem trace_eq_one_add_det_of_no_fixed_point (hE : finrank K E = 2)
    (A : E →ₗ[K] E) (b : E) (hf : ∀ x : E, A x + b ≠ x) :
    LinearMap.trace K E A = 1 + LinearMap.det A := by
  classical
  let e := finBasisOfFinrankEq K E hE
  have he := det_id_sub_eq_zero_of_no_fixed_point A b hf
  rw [← LinearMap.det_toMatrix e, map_sub, LinearMap.toMatrix_id, Matrix.det_fin_two] at he
  simp only [Matrix.sub_apply, Matrix.one_apply, ite_true, ite_false, zero_ne_one,
    one_ne_zero] at he
  rw [LinearMap.trace_eq_matrix_trace K e, Matrix.trace_fin_two,
    ← LinearMap.det_toMatrix e, Matrix.det_fin_two]
  linear_combination -he

end ComplexGeometry
