module

public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundingLoss
import ComplexGeometry.Curve.Divisor.DivisorClass
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Class of a power after clearing denominators
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T1Space B] (A : LineCocycle ℂ B ι) (Q : Function.locallyFinsupp B ℚ) (k : ℕ)

variable [CompactSpace B]

/-- The integral twist obtained by clearing all coefficients at once. -/
def clearedLine : LineCocycle ℂ B (ι × B) :=
  roundedLine A Q (commonDenominator Q)

omit [T1Space B] in
theorem picardClass_roundedLine_correction :
    (((roundedLine A Q k).power (commonDenominator Q)).tensor
      (line (roundingLoss Q k))).picardClass =
      (clearedLine A Q).picardClass ^ k := by
  have hd : commonDenominator Q • roundedDivisor Q k + roundingLoss Q k =
      k • roundedDivisor Q (commonDenominator Q) := by
    simp [roundingLoss]
  rw [LineCocycle.picardClass_tensor, LineCocycle.picardClass_power, zpow_natCast,
    picardClass_roundedLine, mul_pow]
  rw [← picardClass_nsmul, mul_assoc, ← picardClass_add, hd, picardClass_nsmul]
  simp only [clearedLine, picardClass_roundedLine, mul_pow]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

omit [T1Space B] in
theorem isTorsion_roundedLine_correction (ht : (clearedLine A Q).IsTorsion) :
    (((roundedLine A Q k).power (commonDenominator Q)).tensor
      (line (roundingLoss Q k))).IsTorsion := by
  rw [LineCocycle.isTorsion_iff_isOfFinOrder, picardClass_roundedLine_correction]
  exact ((LineCocycle.isTorsion_iff_isOfFinOrder _).mp ht).pow

end ComplexGeometry.CurveDivisor
