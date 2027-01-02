module

public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
import Mathlib.Tactic.Positivity.Finset
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDegree
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDivisor

/-!
# Bounded rounding error and growth in every degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open scoped Classical

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]
  (Q : Function.locallyFinsupp B ℚ) (d : ℤ)

/-- Each coefficient contributes an error of less than one, independently
of its denominator or sign. -/
theorem rationalDegree_mul_le_roundedDegree_add (k : ℕ) :
    (k : ℚ) * rationalDegree Q d ≤
      (roundedDegree Q d k : ℚ) + Q.finite_support.toFinset.card := by
  simp only [roundedDegree, rationalDegree, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum, mul_add, Finset.mul_sum, add_assoc]
  apply (add_le_add_iff_left _).mpr
  calc
    _ ≤ ∑ b ∈ Q.finite_support.toFinset, ((⌊(k : ℚ) * Q b⌋ : ℚ) + 1) :=
      Finset.sum_le_sum fun _ _ ↦ (Int.lt_floor_add_one _).le
    _ = _ := by simp [Finset.sum_add_distrib]

theorem tendsto_roundedDegree_of_pos (hp : 0 < rationalDegree Q d) :
    Tendsto (roundedDegree Q d) atTop atTop := by
  refine tendsto_atTop.2 fun i ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (((i : ℚ) + Q.finite_support.toFinset.card) /
    rationalDegree Q d)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := rationalDegree_mul_le_roundedDegree_add Q d n
  have hh := (div_lt_iff₀ hp).mp (hN.trans_le (Nat.cast_le.mpr hn))
  exact_mod_cast (add_le_add_iff_right _).mp (hh.le.trans h)

theorem roundedDegree_add_commonDenominator (n : ℕ) :
    roundedDegree Q d (n + commonDenominator Q) =
      roundedDegree Q d n + roundedDegree Q d (commonDenominator Q) := by
  have he (b : B) :
      ⌊((n + commonDenominator Q : ℕ) : ℚ) * Q b⌋ =
        ⌊(n : ℚ) * Q b⌋ + ⌊(commonDenominator Q : ℚ) * Q b⌋ := by
    rw [Nat.cast_add, add_mul]
    have h := (floor_mul_eq_iff_den_dvd _ _).mpr
      ((commonDenominator_dvd_iff Q _).mp dvd_rfl b)
    conv_lhs => rw [← h, Int.floor_add_intCast]
  simp only [roundedDegree, he, Finset.sum_add_distrib]
  rw [Nat.cast_add]
  ring

end ComplexGeometry.CurveDivisor
