module

public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDivisor
import Mathlib.Tactic.Positivity.Finset

/-!
# The effective divisor lost by taking integral parts

Its vanishing detects the exact period, with no sign condition.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] (Q : Function.locallyFinsupp B ℚ)
  (k : ℕ)

variable [CompactSpace B]

def roundingLoss : Function.locallyFinsupp B ℤ :=
  k • roundedDivisor Q (commonDenominator Q) - commonDenominator Q • roundedDivisor Q k

theorem roundingLoss_apply (b : B) :
    ((roundingLoss Q k b : ℤ) : ℚ) =
      (commonDenominator Q : ℚ) * ((k : ℚ) * Q b - ⌊(k : ℚ) * Q b⌋) := by
  change (((k : ℤ) * roundedDivisor Q (commonDenominator Q) b -
    (commonDenominator Q : ℤ) * roundedDivisor Q k b : ℤ) : ℚ) = _
  push_cast
  rw [roundedDivisor_commonDenominator, roundedDivisor_apply]
  ring

theorem roundingLoss_nonneg : 0 ≤ roundingLoss Q k := by
  intro b
  have hh : (0 : ℚ) ≤ (roundingLoss Q k b : ℤ) := by
    rw [roundingLoss_apply]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Int.floor_le _))
  exact_mod_cast hh

theorem roundingLoss_eq_zero_iff :
    roundingLoss Q k = 0 ↔ commonDenominator Q ∣ k := by
  constructor
  · intro he
    apply (commonDenominator_dvd_iff Q k).mpr
    intro b
    apply (floor_mul_eq_iff_den_dvd k (Q b)).mp
    have hb := congrFun (congrArg DFunLike.coe he) b
    have hh := roundingLoss_apply Q k b
    have hn : (commonDenominator Q : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (commonDenominator_pos Q).ne'
    have hz : (commonDenominator Q : ℚ) *
        ((k : ℚ) * Q b - ⌊(k : ℚ) * Q b⌋) = 0 := by
      rw [← hh, hb]
      rfl
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn) |>.symm
  · intro hd
    ext b
    have hh := (floor_mul_eq_iff_den_dvd k (Q b)).mpr ((commonDenominator_dvd_iff Q k).mp hd b)
    have hz : ((roundingLoss Q k b : ℤ) : ℚ) = 0 := by
      rw [roundingLoss_apply, hh, sub_self, mul_zero]
    exact_mod_cast hz

end ComplexGeometry.CurveDivisor
