module

public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
public import ComplexGeometry.LineBundle.Picard.TorsionProduct

/-!
# A section cannot compensate for a nonzero rounding loss

When the cleared line is torsion, a nonzero section yields a frame
and forces the correction divisor to vanish.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T1Space B] (A : LineCocycle ℂ B ι) (Q : Function.locallyFinsupp B ℚ) (k : ℕ)
  [CompactSpace B] [ConnectedSpace B]
  (ht : (clearedLine A Q).IsTorsion)

include ht

omit [T1Space B] in
theorem zero_loss_of_section {s : (roundedLine A Q k).sections} (hs : s ≠ 0) :
    roundingLoss Q k = 0 ∧ ∀ b, s.val b ≠ 0 := by
  have hcorr := isTorsion_roundedLine_correction A Q k ht
  have hn := LineCocycle.IsTorsion.nowhere_zero_power_factors (commonDenominator_pos Q)
    hcorr hs (canonicalSection_ne_zero (roundingLoss Q k) (roundingLoss_nonneg Q k))
  refine ⟨?_, hn.1⟩
  ext b
  have hh := hn.2 b
  rw [canonicalSection_apply] at hh
  simpa using hh

omit [T1Space B] in
theorem period_dvd_of_section {s : (roundedLine A Q k).sections} (hs : s ≠ 0) :
    commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k := by
  obtain ⟨hloss, hframe⟩ := zero_loss_of_section A Q k ht hs
  obtain ⟨j, hj⟩ := (roundingLoss_eq_zero_iff Q k).mp hloss
  have htriv : (roundedLine A Q k).IsTrivial := ⟨s, hframe⟩
  have hjdiv : orderOf (clearedLine A Q).picardClass ∣ j := by
    apply (isTrivial_roundedLine_mul_iff A Q j).mp
    simpa [← hj] using htriv
  simpa [hj] using Nat.mul_dvd_mul_left (commonDenominator Q) hjdiv

end ComplexGeometry.CurveDivisor
