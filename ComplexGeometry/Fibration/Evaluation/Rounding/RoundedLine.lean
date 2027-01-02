module

public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDivisor
import ComplexGeometry.Curve.Divisor.DivisorClass
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.Curve.Divisor.DivisorLine
public import ComplexGeometry.LineBundle.Picard.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The line associated to a rounded multiple of a rational twist
-/

public noncomputable section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (A : LineCocycle ℂ B ι) (Q : Function.locallyFinsupp B ℚ) (k : ℕ)

/-- The tensor product of the $k$th power of $A$ and the line bundle of the divisor
whose coefficient at $x$ is $\lfloor k Q(x)\rfloor$. -/
@[expose] def roundedLine : LineCocycle ℂ B (ι × B) :=
  (A.power k).tensor (line (roundedDivisor Q k))

theorem picardClass_nsmul (D : Function.locallyFinsupp B ℤ) :
    (line (k • D)).picardClass = (line D).picardClass ^ k := by
  simpa only [natCast_zsmul, zpow_natCast] using picardClass_zsmul D (k : ℤ)

theorem picardClass_roundedLine :
    (roundedLine A Q k).picardClass =
      A.picardClass ^ k * (line (roundedDivisor Q k)).picardClass := by
  rw [roundedLine, LineCocycle.picardClass_tensor, LineCocycle.picardClass_power, zpow_natCast]

variable [CompactSpace B]

theorem picardClass_roundedLine_mul :
    (roundedLine A Q (commonDenominator Q * k)).picardClass =
      (roundedLine A Q (commonDenominator Q)).picardClass ^ k := by
  rw [picardClass_roundedLine, roundedDivisor_mul_commonDenominator,
    picardClass_nsmul, picardClass_roundedLine, mul_pow, pow_mul]

theorem isTrivial_roundedLine_mul_iff :
    (roundedLine A Q (commonDenominator Q * k)).IsTrivial ↔
      orderOf (roundedLine A Q (commonDenominator Q)).picardClass ∣ k := by
  rw [← LineCocycle.picardClass_eq_one_iff, picardClass_roundedLine_mul,
    ← orderOf_dvd_iff_pow_eq_one]

end ComplexGeometry.CurveDivisor
