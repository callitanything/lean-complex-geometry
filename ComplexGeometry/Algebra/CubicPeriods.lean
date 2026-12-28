module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The real and complex multipliers of a cubic substitution
-/

public section

namespace ComplexGeometry

theorem exists_cubic_multipliers :
    ∃ (a : ℝ) (b : ℂ), 1 < a ∧ b.im ≠ 0 ∧ a * ‖b‖ ^ 2 = 1 ∧
      a ^ 3 = a + 1 ∧ b ^ 3 = b + 1 := by
  let P : ℝ → ℝ := fun x ↦ x ^ 3 - x - 1
  have hPc : Continuous P := by dsimp [P]; fun_prop
  have hmid : (0 : ℝ) ∈ Set.Icc (P 1) (P (3 / 2)) := by norm_num [P]
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    hPc.continuousOn hmid
  have ha1 : 1 < a := by
    have ha' := ha.1
    change a ^ 3 - a - 1 = 0 at he
    by_contra h
    have : a = 1 := le_antisymm (le_of_not_gt h) ha'
    subst a
    norm_num at he
  have ha3 : a ^ 3 = a + 1 := by dsimp [P] at he; linarith
  have ha0 : 0 < a := by linarith
  have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt ha0)
  have ht : 0 < a⁻¹ - a ^ 2 / 4 := by
    have h3 : a ^ 3 < 4 := by nlinarith [ha.2]
    have hh : 0 < a * (a⁻¹ - a ^ 2 / 4) := by nlinarith [ha3, hai]
    exact pos_of_mul_pos_right hh ha0.le
  let t := Real.sqrt (a⁻¹ - a ^ 2 / 4)
  have ht0 : 0 < t := Real.sqrt_pos.2 ht
  have ht2 : t ^ 2 = a⁻¹ - a ^ 2 / 4 := Real.sq_sqrt ht.le
  let b : ℂ := ⟨-a / 2, t⟩
  have hnorm : ‖b‖ ^ 2 = a⁻¹ := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply]
    change (-a / 2) * (-a / 2) + t * t = a⁻¹
    nlinarith [ht2]
  have hquad : b ^ 2 + (a : ℂ) * b + (a⁻¹ : ℝ) = 0 := by
    apply Complex.ext
    · simp [b, Complex.mul_re, pow_two]
      nlinarith [ht2]
    · simp [b, Complex.mul_im, pow_two]
      ring
  refine ⟨a, b, ha1, by simpa [b] using ht0.ne', ?_, ha3, ?_⟩
  · rw [hnorm, hai]
  · have ha3C : (a : ℂ) ^ 3 = a + 1 := by exact_mod_cast ha3
    have haiC : (a : ℂ) * (a⁻¹ : ℝ) = 1 := by exact_mod_cast hai
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ha0)
    have hcoef : (a : ℂ) ^ 2 - (a⁻¹ : ℝ) = 1 := by
      apply mul_left_cancel₀ haC
      have hh : (a : ℂ) * ((a : ℂ) ^ 2 - (a⁻¹ : ℝ) - 1) = 0 := by
        linear_combination ha3C - haiC
      linear_combination hh
    have hh : b ^ 3 - b - 1 = 0 := by
      linear_combination (b - (a : ℂ)) * hquad + b * hcoef + haiC
    linear_combination hh

end ComplexGeometry
