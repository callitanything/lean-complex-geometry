module

import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLineBounds
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLinePeriod
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDimension
import ComplexGeometry.Fibration.Evaluation.Rounding.ZeroRoundingLoss

/-!
# Kodaira dimension from a rounded formula on a progression

The index of the progression can be any positive integer. The conclusions
about Kodaira dimension concern the whole canonical ring.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology ENat Classical

namespace ComplexGeometry.CurveDivisor

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {d : ℕ} (hd : 0 < d)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {ι : Type*} (A : LineCocycle ℂ B ι) (Q : Function.locallyFinsupp B ℚ)
  (h : ∀ k : ℕ, plurigenus E M (d * k) = Module.finrank ℂ (roundedLine A Q k).sections)

include hd h

theorem kodairaDimension_le_one_of_roundedLine : kodairaDimension E M ≤ 1 := by
  apply kodairaDimension_le_of_plurigenus_bound_multiples hd 1
    (⌈rationalDegree Q A.degree⌉₊ + 1)
  intro k
  rw [h k]
  simpa using finrank_roundedLine_le_linear A Q k

theorem kodairaDimension_eq_bot_of_neg (hneg : rationalDegree Q A.degree < 0) :
    kodairaDimension E M = ⊥ := by
  apply (kodairaDimension_eq_bot_iff_multiples E M hd).mpr
  intro k hk
  rw [h k]
  exact finrank_roundedLine_of_neg A Q k hneg hk

theorem kodairaDimension_eq_one_of_pos (hpos : 0 < rationalDegree Q A.degree) :
    kodairaDimension E M = 1 := by
  apply kodairaDimension_eq_one_of_linear_multiples hd
    (⌈rationalDegree Q A.degree⌉₊ + 1)
  · intro k
    rw [h k]
    exact finrank_roundedLine_le_linear A Q k
  · refine ⟨commonDenominator Q * (curveGenus B + 1),
      Nat.mul_pos (commonDenominator_pos Q) (Nat.zero_lt_succ _), ?_⟩
    rw [h]
    exact one_lt_finrank_roundedLine_of_pos A Q hpos

theorem kodairaDimension_of_zero (hz : rationalDegree Q A.degree = 0) :
    kodairaDimension E M = if (clearedLine A Q).IsTorsion then 0 else ⊥ := by
  let t := commonDenominator Q * orderOf (clearedLine A Q).picardClass
  have hp : ∀ k, 0 < k → plurigenus E M (d * k) = if t ∣ k then 1 else 0 := by
    intro k _
    rw [h k]
    exact finrank_roundedLine_of_zero A Q k hz
  have hh := kodairaDimension_of_period_multiples hd t hp
  by_cases ht : (clearedLine A Q).IsTorsion
  · have htn : t ≠ 0 := (clearedLine_isTorsion_iff_period_ne_zero A Q).mp ht
    simpa [ht, htn] using hh
  · have ht0 : t = 0 := by
      by_contra hn
      exact ht ((clearedLine_isTorsion_iff_period_ne_zero A Q).mpr hn)
    simpa [ht, ht0] using hh

theorem kodairaDimension_of_roundedLine :
    kodairaDimension E M =
      if rationalDegree Q A.degree < 0 then ⊥
      else if 0 < rationalDegree Q A.degree then 1
      else if (clearedLine A Q).IsTorsion then 0 else ⊥ := by
  by_cases hn : rationalDegree Q A.degree < 0
  · simp only [hn, ite_true]
    exact kodairaDimension_eq_bot_of_neg hd A Q h hn
  · by_cases hp : 0 < rationalDegree Q A.degree
    · simp only [hn, hp, ite_false, ite_true]
      exact kodairaDimension_eq_one_of_pos hd A Q h hp
    · have hz : rationalDegree Q A.degree = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      simp only [hn, hp, ite_false]
      exact kodairaDimension_of_zero hd A Q h hz

end ComplexGeometry.CurveDivisor
