module

public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Absence of periodic points for diagonal lattice actions
-/

public section

open Function

namespace ComplexGeometry

theorem eq_zero_of_periodic_diagonal {F : Type*} [NormedField F]
    (L : Submodule ℤ (ℝ × F)) (T : L →+ L) {a : ℝ} {b : F}
    (ha : 1 < a) (hb : ‖b‖ ≠ 1)
    (he : ∀ x : L, (T x).val = (a * x.val.1, b * x.val.2))
    (n : ℕ) (hn : 0 < n) (x : L) (hx : T^[n] x = x) : x = 0 := by
  have hi (k : ℕ) : (T^[k] x).val = (a ^ k * x.val.1, b ^ k * x.val.2) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [iterate_succ_apply', he, ih, pow_succ', mul_assoc]
  have he' := hi n
  rw [hx] at he'
  have h₁ : a ^ n * x.val.1 = x.val.1 := congrArg Prod.fst he'.symm
  have h₂ : b ^ n * x.val.2 = x.val.2 := congrArg Prod.snd he'.symm
  apply Subtype.ext
  apply Prod.ext
  · by_contra hx'
    exact (one_lt_pow₀ ha hn.ne').ne' ((mul_eq_right₀ hx').mp h₁)
  by_contra hx'
  exact hb (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, (mul_eq_right₀ hx').mp h₂⟩).norm_eq_one

end ComplexGeometry
