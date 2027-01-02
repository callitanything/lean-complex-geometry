module

import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLineDegree
import ComplexGeometry.Curve.Degree.NonpositiveDegree
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
import ComplexGeometry.LineBundle.Picard.Order

/-!
# The exact sequence of dimensions in rational degree zero

The order of a class of infinite order is zero. Divisibility by zero
therefore retains the constant section in degree zero and excludes
all positive degrees.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {ι : Type*} (A : LineCocycle ℂ B ι) (Q : Function.locallyFinsupp B ℚ) (k : ℕ)

theorem isTrivial_roundedLine_iff_of_zero (hd : rationalDegree Q A.degree = 0) :
    (roundedLine A Q k).IsTrivial ↔
      commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k := by
  by_cases hk : commonDenominator Q ∣ k
  · obtain ⟨j, rfl⟩ := hk
    simpa only [clearedLine, Nat.mul_dvd_mul_iff_left (commonDenominator_pos Q)] using
      (isTrivial_roundedLine_mul_iff A Q j)
  · have hn : ¬ (roundedLine A Q k).IsTrivial := by
      intro ht
      have hzero := ht.degree_eq_zero
      have hneg := degree_roundedLine_neg_of_zero A Q k hd hk
      omega
    have hnd : ¬ commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k := by
      intro h
      exact hk ((Nat.dvd_mul_right _ _).trans h)
    simp [hn, hnd]

theorem finrank_roundedLine_of_zero (hd : rationalDegree Q A.degree = 0) :
    Module.finrank ℂ (roundedLine A Q k).sections =
      if commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k then 1 else 0 := by
  by_cases hk : commonDenominator Q ∣ k
  · obtain ⟨j, rfl⟩ := hk
    have hz : (roundedLine A Q (commonDenominator Q * j)).degree = 0 := by
      rw [degree_roundedLine_mul, (degree_clearedLine_zero_iff A Q).mpr hd, mul_zero]
    rw [LineCocycle.finrank_of_degree_zero hz]
    rw [isTrivial_roundedLine_iff_of_zero A Q _ hd]
    by_cases h : commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣
        commonDenominator Q * j <;> simp [h]
  · have hz : (roundedLine A Q k).degree < 0 := degree_roundedLine_neg_of_zero A Q k hd hk
    have hnd : ¬ commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k := by
      intro h
      exact hk ((Nat.dvd_mul_right _ _).trans h)
    rw [LineCocycle.finrank_eq_zero_of_degree_neg hz]
    simp [hnd]

theorem finrank_roundedLine_of_zero_of_not_torsion (hd : rationalDegree Q A.degree = 0)
    (ht : ¬ (clearedLine A Q).IsTorsion) (hk : 0 < k) :
    Module.finrank ℂ (roundedLine A Q k).sections = 0 := by
  have hz : orderOf (clearedLine A Q).picardClass = 0 :=
    orderOf_eq_zero_iff.mpr (fun h ↦ ht ((clearedLine A Q).isTorsion_iff_isOfFinOrder.mpr h))
  rw [finrank_roundedLine_of_zero A Q k hd, hz]
  simp [Nat.ne_of_gt hk]

omit [ConnectedSpace B] in
omit [T2Space B] in
theorem clearedLine_isTorsion_iff_period_ne_zero :
    (clearedLine A Q).IsTorsion ↔
      commonDenominator Q * orderOf (clearedLine A Q).picardClass ≠ 0 := by
  rw [(clearedLine A Q).isTorsion_iff_isOfFinOrder, ← orderOf_pos_iff]
  simp only [mul_ne_zero_iff, Nat.pos_iff_ne_zero]
  exact ⟨fun h ↦ ⟨Nat.ne_of_gt (commonDenominator_pos Q), h⟩, And.right⟩

end ComplexGeometry.CurveDivisor
