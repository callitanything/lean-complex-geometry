module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Topology.LocallyFinsupp
import Mathlib.Tactic.Positivity.Finset

/-!
# Rounding a rational divisor on a compact space

These numbers also apply to signed coefficients. The integer part
is taken at each point before summation.
-/

@[expose] public noncomputable section

open Function Set
open scoped Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]
  (Q : Function.locallyFinsupp B ℚ) (d : ℤ) (k : ℕ)

/-- Least positive multiple that clears every local denominator. -/
def commonDenominator : ℕ := Q.finite_support.toFinset.lcm fun b ↦ (Q b).den

/-- Degree with the rational part intact. -/
def rationalDegree : ℚ := d + ∑ b ∈ Q.finite_support.toFinset, Q b

/-- Degree after scaling and rounding down at each point. -/
def roundedDegree : ℤ :=
  (k : ℤ) * d + ∑ b ∈ Q.finite_support.toFinset, ⌊(k : ℚ) * Q b⌋

theorem commonDenominator_pos : 0 < commonDenominator Q := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro b hb
  exact (Q b).den_ne_zero

theorem commonDenominator_dvd_iff :
    commonDenominator Q ∣ k ↔ ∀ b, (Q b).den ∣ k := by
  rw [commonDenominator, Finset.lcm_dvd_iff]
  constructor
  · intro h b
    by_cases hb : b ∈ Q.finite_support.toFinset
    · exact h b hb
    · have hz : Q b = 0 := by
        simpa using hb
      simp [hz]
  · intro h b hb
    exact h b

theorem floor_mul_eq_iff_den_dvd (q : ℚ) :
    (⌊(k : ℚ) * q⌋ : ℚ) = (k : ℚ) * q ↔ q.den ∣ k := by
  constructor
  · intro h
    by_cases hk : k = 0
    · simp [hk]
    · have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have he : q = (⌊(k : ℚ) * q⌋ : ℚ) / (k : ℚ) := by
        apply eq_div_iff hkq |>.mpr
        simpa [mul_comm] using h.symm
      have hd := Rat.den_dvd ⌊(k : ℚ) * q⌋ (k : ℤ)
      rw [Rat.divInt_eq_div] at hd
      have hd' : (q.den : ℤ) ∣ (k : ℤ) := by simpa [← he] using hd
      exact Int.natCast_dvd_natCast.mp hd'
  · rintro ⟨n, hn⟩
    have he : (k : ℚ) * q = ((n : ℤ) * q.num : ℤ) := by
      have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      calc
        (k : ℚ) * q = ((q.den : ℚ) * (n : ℚ)) * ((q.num : ℚ) / q.den) := by
          rw [q.num_div_den, hn, Nat.cast_mul]
        _ = ((n : ℤ) * q.num : ℤ) := by
          push_cast
          field_simp
    rw [he, Int.floor_intCast]

end ComplexGeometry.CurveDivisor
