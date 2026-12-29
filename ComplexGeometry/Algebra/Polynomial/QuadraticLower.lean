module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Incompatibility of a quadratic lower estimate with a linear upper estimate
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Filter

variable {P : ℕ → ℕ} {a b : ℤ} {c d : ℕ}

/-- An estimate with an arbitrary integral constant term and a positive
leading coefficient need only hold along an unbounded set of indices. -/
theorem not_linear_bound_of_quadratic (ha : 0 < a)
    (h : ∃ᶠ m : ℕ in atTop,
      a * (m : ℤ) * (m - 1) + b ≤ (c : ℤ) * P (d * m))
    (C : ℕ) (hC : ∀ j, P j ≤ C * (j + 1)) : False := by
  let D : ℤ := c * (C : ℤ) * (d + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (D + |b| + 2)
  obtain ⟨m, hm, he⟩ := frequently_atTop.mp h N
  have hM : D + |b| + 2 < (m : ℤ) := lt_of_lt_of_le hN (by exact_mod_cast hm)
  have hm' : 1 ≤ (m : ℤ) := by linarith [abs_nonneg b]
  have h1 : (m : ℤ) * (m - 1) ≤ a * (m : ℤ) * (m - 1) := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by have := sub_nonneg.mpr hm'; positivity) ha
  have h2 : (c : ℤ) * P (d * m) ≤ D * m := by
    have hu : (P (d * m) : ℤ) ≤ (C : ℤ) * (d * (m : ℤ) + 1) := by exact_mod_cast hC (d * m)
    unfold D
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.trans
      (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))) (by positivity)
  have h3 : (D + |b| + 1) * m < ((m : ℤ) - 1) * m :=
    mul_lt_mul_of_pos_right (by linarith) (by linarith)
  nlinarith [neg_le_abs b, mul_nonneg (abs_nonneg b) (sub_nonneg.mpr hm')]

end ComplexGeometry
