module

public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Orders of roots of unity with rational real part

The sum of a root of unity and its complex conjugate is integral. When
rational, the sum must be one of the integers from minus two to two.
-/

public section

namespace ComplexGeometry

theorem order_of_primitive_root_rat_re {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hz : IsPrimitiveRoot z n) (hq : ∃ q : ℚ, (q : ℝ) = z.re) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  have hzint : IsIntegral ℤ z := hz.isIntegral hn
  have hcint : IsIntegral ℤ (starRingEnd ℂ z) := hzint.map Complex.conjAe
  have hsum : IsIntegral ℤ (z + starRingEnd ℂ z) := hzint.add hcint
  obtain ⟨q, hq⟩ := hq
  have hrat : z + starRingEnd ℂ z ∈ Set.range (Rat.cast : ℚ → ℂ) := by
    refine ⟨2 * q, ?_⟩
    apply Complex.ext
    · simp [hq, mul_comm]
      ring
    · simp
  obtain ⟨k, hk⟩ := hsum.mem_range_ratCast_iff.mp hrat
  have hnorm : ‖z‖ = 1 := hz.norm'_eq_one (Nat.ne_of_gt hn)
  have hbound : -1 ≤ z.re ∧ z.re ≤ 1 := by
    have ha := Complex.abs_re_le_norm z
    rw [hnorm] at ha
    exact abs_le.mp ha
  have hkr := congrArg Complex.re hk
  simp at hkr
  have hklo : (-2 : ℤ) ≤ k := by exact_mod_cast (show (-2 : ℝ) ≤ k by linarith [hbound.1])
  have hkhi : k ≤ (2 : ℤ) := by exact_mod_cast (show (k : ℝ) ≤ 2 by linarith [hbound.2])
  have hprod : z * starRingEnd ℂ z = 1 := by simpa [hnorm] using Complex.mul_conj' z
  have heq : z ^ 2 - (k : ℂ) * z + 1 = 0 := by
    calc
      z ^ 2 - (k : ℂ) * z + 1 = 1 - z * starRingEnd ℂ z := by rw [hk]; ring
      _ = 0 := by rw [hprod]; ring
  have hpow : z ^ 4 = 1 ∨ z ^ 6 = 1 := by
    interval_cases k <;> norm_num at heq
    · left
      have hs : (z + 1) ^ 2 = 0 := by linear_combination heq
      have ht : z + 1 = 0 := by by_contra hh; exact pow_ne_zero 2 hh hs
      have hz' : z = -1 := by linear_combination ht
      norm_num [hz']
    · right
      have hs : z ^ 3 = 1 := by linear_combination (z - 1) * heq
      calc
        z ^ 6 = (z ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hs]; norm_num
    · left
      linear_combination (z ^ 2 - 1) * heq
    · right
      have hs : z ^ 3 = -1 := by linear_combination (z + 1) * heq
      calc
        z ^ 6 = (z ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hs]; norm_num
    · left
      have hs : (z - 1) ^ 2 = 0 := by linear_combination heq
      have ht : z - 1 = 0 := by by_contra hh; exact pow_ne_zero 2 hh hs
      have hz' : z = 1 := by linear_combination ht
      norm_num [hz']
  rcases hpow with h4 | h6
  · have hd := hz.dvd_of_pow_eq_one 4 h4
    have hb := Nat.le_of_dvd (by decide : 0 < 4) hd
    interval_cases n <;> norm_num at *
  · have hd := hz.dvd_of_pow_eq_one 6 h6
    have hb := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases n <;> norm_num at *

end ComplexGeometry
