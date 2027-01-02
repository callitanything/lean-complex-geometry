module

public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
import ComplexGeometry.Curve.Divisor.DivisorClass

/-!
# Clearing an empty rational divisor
-/

public section

open TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B]

@[simp] theorem roundedDivisor_zero (k : ℕ) :
    roundedDivisor (0 : Function.locallyFinsupp B ℚ) k = 0 := by
  ext b
  simp

@[simp] theorem commonDenominator_zero [CompactSpace B] :
    commonDenominator (0 : Function.locallyFinsupp B ℚ) = 1 := by
  apply Nat.dvd_antisymm
  · apply (commonDenominator_dvd_iff _ _).mpr
    intro b
    simp
  · exact one_dvd _

variable {ι : Type*} [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  (A : LineCocycle ℂ B ι)

omit [T1Space B] in
@[simp] theorem picardClass_roundedLine_zero (k : ℕ) :
    (roundedLine A 0 k).picardClass = A.picardClass ^ k := by
  rw [picardClass_roundedLine, roundedDivisor_zero]
  have hz : (line (0 : Function.locallyFinsupp B ℤ)).picardClass = 1 := (toPicard B).map_one
  rw [hz, mul_one]

omit [T1Space B] in
@[simp] theorem picardClass_clearedLine_zero [CompactSpace B] :
    (clearedLine A 0).picardClass = A.picardClass := by
  simp [clearedLine]

end ComplexGeometry.CurveDivisor
