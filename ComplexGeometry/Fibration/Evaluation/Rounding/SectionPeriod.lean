module

import ComplexGeometry.Fibration.Evaluation.Rounding.ZeroRoundingLoss
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
import ComplexGeometry.LineBundle.Section.Compact

/-!
# Exact section period of a rational twist over a compact connected curve
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T1Space B] (A : LineCocycle ℂ B ι) (Q : Function.locallyFinsupp B ℚ) (k : ℕ)
  [CompactSpace B] [ConnectedSpace B]
  (ht : (clearedLine A Q).IsTorsion)

omit [ConnectedSpace B] in
omit [T1Space B] in
theorem isTrivial_roundedLine_of_period_dvd
    (h : commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k) :
    (roundedLine A Q k).IsTrivial := by
  obtain ⟨j, rfl⟩ := h
  rw [mul_assoc]
  apply (isTrivial_roundedLine_mul_iff A Q _).mpr
  exact dvd_mul_right _ _

include ht in
omit [T1Space B] in
theorem finrank_roundedLine_of_torsion :
    Module.finrank ℂ (roundedLine A Q k).sections =
      if commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k then 1 else 0 := by
  by_cases hk : commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k
  · simp only [hk, ↓reduceIte]
    exact (isTrivial_roundedLine_of_period_dvd A Q k hk).finrank_eq_one
  · simp only [hk, ↓reduceIte]
    have hb : (roundedLine A Q k).sections = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro s hs
      by_contra hn
      exact hk (period_dvd_of_section A Q k ht (s := ⟨s, hs⟩)
        (fun he ↦ hn (congrArg Subtype.val he)))
    rw [hb, finrank_bot]

end ComplexGeometry.CurveDivisor
