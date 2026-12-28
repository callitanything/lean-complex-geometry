module

public import ComplexGeometry.Analysis.Gluing.Majorant.NonlinearBlocks

/-!
# Summing nonlinear substitutions through a finite order
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal

namespace ComplexGeometry.SeriesMajorant

variable {R : ℝ} {a : ℕ → ℝ}

theorem sum_nonlinear_le (N : ℕ) (hR : 0 ≤ R) (ha : ∀ n, 0 ≤ a n) :
    ∑ n ∈ Icc 2 (N+1), nonlinear R a n ≤
      ∑ m ∈ Icc 2 (N+1), (R * ∑ k ∈ Icc 1 N, a k) ^ m := by
  let F := fun p : Σ m, Fin m → ℕ ↦ R ^ p.1 * ∏ i, a (p.2 i)
  calc
    _ = ∑ p ∈ ((Icc 2 (N+1)).sigma higher).image encode, F p := by
      rw [sum_image encode_injective.injOn,sum_sigma]
      rfl
    _ ≤ ∑ p ∈ words N, F p := by
      exact sum_le_sum_of_subset_of_nonneg (image_subset_words N) fun p _ _ ↦
        mul_nonneg (pow_nonneg hR _) (prod_nonneg fun _ _ ↦ ha _)
    _ = _ := by
      rw [words,sum_sigma]
      apply sum_congr rfl
      intro m _
      rw [mul_pow, sum_pow', mul_sum]

theorem nonlinear_rescale (R : ℝ) (a : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    nonlinear R a n * r ^ n = nonlinear R (fun k ↦ a k * r ^ k) n := by
  rw [nonlinear,sum_mul,nonlinear]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, c.sum_blocksFun, mul_assoc]

theorem sum_powers (x : ℝ) (N : ℕ) :
    (1-x) * (∑ m ∈ Icc 2 (N+1), x ^ m) = x^2 - x^(N+2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 2 ≤ N + 1 + 1), mul_add,ih,
      show N.succ + 2 = N + 2 + 1 by omega,pow_succ x (N+2)]
    ring

theorem sum_powers_le (N : ℕ) (hR : 0 ≤ R) (h : R ≤ 1 / 2) :
    ∑ m ∈ Icc 2 (N+1), R ^ m ≤ 2 * R^2 := by
  have ht : 0 ≤ ∑ m ∈ Icc 2 (N+1), R ^ m :=
    sum_nonneg fun _ _ ↦ pow_nonneg hR _
  have he := sum_powers R N
  nlinarith [mul_le_mul_of_nonneg_right h ht, pow_nonneg hR (N+2)]

end ComplexGeometry.SeriesMajorant
