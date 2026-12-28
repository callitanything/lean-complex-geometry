module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring

/-!
# A nonzero pair of integers as a positive multiple of a primitive vector
-/

public section

open Function

namespace ComplexGeometry

theorem exists_primitive_integer_pair {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ (n : ℕ) (_ : 0 < n) (u v s t : ℤ),
      a = (n : ℤ) * u ∧ b = (n : ℤ) * v ∧ u * s + v * t = 1 := by
  have hg : 0 < Int.gcd a b := by
    rcases h with ha | hb
    · exact Int.gcd_pos_of_ne_zero_left b ha
    · exact Int.gcd_pos_of_ne_zero_right a hb
  obtain ⟨u, v, huv, ha, hb⟩ := Int.exists_gcd_one hg
  obtain ⟨s, t, hst⟩ := Int.isCoprime_iff_gcd_eq_one.mpr huv
  refine ⟨Int.gcd a b, hg, u, v, s, t, ?_, ?_, ?_⟩
  · simpa only [mul_comm] using ha
  · simpa only [mul_comm] using hb
  · simpa only [mul_comm] using hst

end ComplexGeometry
