module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Newton's identities for a matrix

For a square matrix `M` over a commutative ring the coefficients `eₖ` of `det (1 + X M)` satisfy
`(k + 1) eₖ₊₁ = ∑ (-1)^b eₖ₋ᵦ tr (M^(b+1))`, where `b` runs from `0` to `k`.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open Polynomial Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **Jacobi's formula** for the derivative of the determinant of a matrix of polynomials. -/
theorem derivative_det (A : Matrix n n R[X]) :
    derivative A.det = trace (A.adjugate * A.map derivative) := by
  refine Eq.trans ?_ (sum_det_updateCol_eq_trace_adjugate_mul A (A.map derivative))
  simp only [Matrix.map_apply]
  simp only [det_apply', derivative_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_sum, derivative_intCast_mul, derivative_prod_finset]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), updateCol_self, mul_comm]
  refine congrArg _ (Finset.prod_congr rfl fun j hj ↦ ?_)
  rw [updateCol_ne (Finset.ne_of_mem_erase hj)]

variable (M : Matrix n n R)

/-- The matrix `1 + X M`. -/
def oneAddMatrix : Matrix n n R[X] := 1 + (X : R[X]) • M.map C

/-- The coefficients of `det (1 + X M)`. -/
def detCoeff (k : ℕ) : R := (oneAddMatrix M).det.coeff k

/-- The coefficients of the adjugate of `1 + X M`. -/
def adjCoeff (k : ℕ) : Matrix n n R := (oneAddMatrix M).adjugate.map (fun p ↦ p.coeff k)

theorem adjugate_mul_coeff (k : ℕ) (N : Matrix n n R) :
    ((oneAddMatrix M).adjugate * N.map C).map (fun p ↦ p.coeff k) = adjCoeff M k * N := by
  ext i j
  simp [adjCoeff, Matrix.mul_apply]

/-- The constant coefficient is one. -/
theorem detCoeff_zero : detCoeff M 0 = 1 := by
  rw [detCoeff, coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
  have h : (evalRingHom (0 : R)).mapMatrix (oneAddMatrix M) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [oneAddMatrix, Matrix.one_apply, hij]
  rw [h, det_one]

theorem adjugate_mul_oneAddMatrix : (oneAddMatrix M).adjugate +
    (X : R[X]) • ((oneAddMatrix M).adjugate * M.map C) = (oneAddMatrix M).det • 1 := by
  rw [← adjugate_mul, oneAddMatrix, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]

theorem adjCoeff_zero : adjCoeff M 0 = 1 := by
  have h := congrArg (fun A : Matrix n n R[X] ↦ A.map (fun p ↦ p.coeff 0))
    (adjugate_mul_oneAddMatrix M)
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coeff_add,
    mul_coeff_zero, coeff_X_zero, zero_mul, add_zero] at hij
  refine hij.trans ?_
  have h0 : (oneAddMatrix M).det.coeff 0 = 1 := detCoeff_zero M
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij, h0]

/-- The recursion of the coefficients of the adjugate. -/
theorem adjCoeff_succ (k : ℕ) :
    adjCoeff M (k + 1) = detCoeff M (k + 1) • 1 - adjCoeff M k * M := by
  have h := congrArg (fun A : Matrix n n R[X] ↦ A.map (fun p ↦ p.coeff (k + 1)))
    (adjugate_mul_oneAddMatrix M)
  rw [← adjugate_mul_coeff, eq_sub_iff_add_eq]
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coeff_add,
    coeff_X_mul] at hij
  refine hij.trans ?_
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij, detCoeff]

theorem adjCoeff_eq (k : ℕ) :
    adjCoeff M k = ∑ b ∈ Finset.range (k + 1), ((-1) ^ b * detCoeff M (k - b)) • M ^ b := by
  induction k with
  | zero => simp [adjCoeff_zero, detCoeff_zero]
  | succ k ih =>
    rw [adjCoeff_succ, ih, Finset.sum_range_succ' _ (k + 1), Finset.sum_mul,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ ?_) (by simp))
    rw [Nat.add_sub_add_right, smul_mul_assoc, ← pow_succ, ← neg_smul]
    congr 1
    ring

/-- **Newton's identities** for the coefficients of `det (1 + X M)`. -/
theorem succ_mul_detCoeff (k : ℕ) : ((k + 1 : ℕ) : R) * detCoeff M (k + 1) =
    ∑ b ∈ Finset.range (k + 1), (-1) ^ b * detCoeff M (k - b) * trace (M ^ (b + 1)) := by
  have hd : (oneAddMatrix M).map derivative = M.map C := by
    ext1 i j
    by_cases hij : i = j <;> simp [oneAddMatrix, hij]
  have h := congrArg (fun p ↦ p.coeff k) (derivative_det (oneAddMatrix M))
  rw [hd] at h
  simp only [coeff_derivative] at h
  have ht : (trace ((oneAddMatrix M).adjugate * M.map C)).coeff k = trace (adjCoeff M k * M) := by
    rw [← adjugate_mul_coeff]
    simp [trace]
  rw [ht, adjCoeff_eq, Finset.sum_mul, trace_sum] at h
  rw [mul_comm, detCoeff]
  push_cast
  refine h.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [smul_mul_assoc, trace_smul, ← pow_succ, smul_eq_mul]

/-- The determinant is the sum of the coefficients. -/
theorem det_one_add_eq_sum : (1 + M).det =
    ∑ k ∈ Finset.range ((oneAddMatrix M).det.natDegree + 1), detCoeff M k := by
  have h : (evalRingHom (1 : R)).mapMatrix (oneAddMatrix M) = 1 + M := by
    ext i j
    by_cases hij : i = j <;> simp [oneAddMatrix, hij]
  rw [← h, ← RingHom.map_det, coe_evalRingHom, eval_eq_sum_range]
  simp [detCoeff]

theorem detCoeff_eq_zero {k : ℕ} (hk : (oneAddMatrix M).det.natDegree < k) : detCoeff M k = 0 :=
  coeff_eq_zero_of_natDegree_lt hk

end IndexInterop.ChernWeil
