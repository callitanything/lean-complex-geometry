module

import ComplexGeometry.Fibration.Evaluation.Rounding.DegreeGrowth
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLineDegree
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The exact eventual dimension and the increment after clearing denominators
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open Module

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {ι : Type*} (A : LineCocycle ℂ B ι) (Q : Function.locallyFinsupp B ℚ)
  (hp : 0 < rationalDegree Q A.degree)

include hp

theorem eventually_finrank_roundedLine :
    ∀ᶠ k : ℕ in atTop, (finrank ℂ (roundedLine A Q k).sections : ℤ) =
      roundedDegree Q A.degree k + 1 - curveGenus B ∧
      0 < finrank ℂ (roundedLine A Q k).sections := by
  filter_upwards [(tendsto_roundedDegree_of_pos Q A.degree hp).eventually
    (eventually_ge_atTop (2 * (curveGenus B : ℤ)))] with k hk
  have hh : 2 * (curveGenus B : ℤ) - 2 < (roundedLine A Q k).degree := by
    rw [degree_roundedLine]
    omega
  have he := (roundedLine A Q k).finrank_of_degree_gt hh
  rw [degree_roundedLine] at he
  exact ⟨he, by omega⟩

theorem eventually_finrank_roundedLine_add :
    ∀ᶠ k : ℕ in atTop, (finrank ℂ (roundedLine A Q (k + commonDenominator Q)).sections : ℤ) =
      finrank ℂ (roundedLine A Q k).sections + (clearedLine A Q).degree := by
  have h := eventually_finrank_roundedLine A Q hp
  filter_upwards [h, (tendsto_add_atTop_nat (commonDenominator Q)).eventually h] with k hk hk'
  rw [hk'.1, hk.1, roundedDegree_add_commonDenominator, clearedLine, degree_roundedLine]
  ring

end ComplexGeometry.CurveDivisor
