module

public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDegree
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Actual degrees of rounded tensor powers and their common multiple

Compute the degree of the line before estimating its section space.
The equality criterion applies to coefficients of either sign.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {ι : Type*} (A : LineCocycle ℂ B ι) (Q : Function.locallyFinsupp B ℚ) (k : ℕ)

theorem degree_roundedLine :
    (roundedLine A Q k).degree = roundedDegree Q A.degree k := by
  rw [roundedLine, LineCocycle.degree_tensor, LineCocycle.degree_power,
    LineCocycle.degree_divisor]
  exact (roundedDegree_of_eq_floor Q A.degree k _ (roundedDivisor_apply Q k)).symm

theorem degree_clearedLine :
    ((clearedLine A Q).degree : ℚ) = (commonDenominator Q : ℚ) * rationalDegree Q A.degree := by
  rw [clearedLine, degree_roundedLine]
  exact roundedDegree_commonDenominator Q A.degree

theorem degree_clearedLine_pos_iff :
    0 < (clearedLine A Q).degree ↔ 0 < rationalDegree Q A.degree := by
  have hp : (0 : ℚ) < commonDenominator Q := Nat.cast_pos.mpr (commonDenominator_pos Q)
  have he := degree_clearedLine A Q
  constructor
  · intro h
    have hq : (0 : ℚ) < (clearedLine A Q).degree := by exact_mod_cast h
    rw [he] at hq
    exact (mul_pos_iff_of_pos_left hp).mp hq
  · intro h
    have hq : (0 : ℚ) < (clearedLine A Q).degree := by rw [he]; exact mul_pos hp h
    exact_mod_cast hq

theorem degree_clearedLine_zero_iff :
    (clearedLine A Q).degree = 0 ↔ rationalDegree Q A.degree = 0 := by
  have hp : (0 : ℚ) < commonDenominator Q := Nat.cast_pos.mpr (commonDenominator_pos Q)
  have he := degree_clearedLine A Q
  constructor
  · intro h
    have hz : ((clearedLine A Q).degree : ℚ) = 0 := by exact_mod_cast h
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hp)
  · intro h
    have hz : ((clearedLine A Q).degree : ℚ) = 0 := by rw [he, h, mul_zero]
    exact_mod_cast hz

theorem degree_roundedLine_mul :
    (roundedLine A Q (commonDenominator Q * k)).degree = (k : ℤ) * (clearedLine A Q).degree := by
  have h := picardClass_roundedLine_mul A Q k
  rw [← zpow_natCast, ← LineCocycle.picardClass_power] at h
  rw [LineCocycle.degree_eq_of_picardClass h, LineCocycle.degree_power]
  rfl

theorem degree_roundedLine_neg_of_zero (h : rationalDegree Q A.degree = 0)
    (hk : ¬ commonDenominator Q ∣ k) : (roundedLine A Q k).degree < 0 := by
  rw [degree_roundedLine]
  have hn : roundedDegree Q A.degree k ≤ 0 := by
    have hh := roundedDegree_le Q A.degree k
    rw [h, mul_zero] at hh
    exact_mod_cast hh
  have hne : roundedDegree Q A.degree k ≠ 0 := by
    intro hz
    apply hk
    apply (roundedDegree_eq_iff Q A.degree k).mp
    simp [hz, h]
  omega

end ComplexGeometry.CurveDivisor
