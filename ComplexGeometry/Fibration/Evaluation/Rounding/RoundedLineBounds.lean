module

import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLineDegree
import ComplexGeometry.Curve.RiemannRoch.SectionBounds
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDimension
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine

/-!
# Dimensions of rounded linear systems on an arbitrary compact connected curve

A positive rational degree may have no sections in small degrees.
The common denominator times one more than the genus always suffices
for two independent sections.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {ι : Type*} (A : LineCocycle ℂ B ι) (Q : Function.locallyFinsupp B ℚ) (k : ℕ)

theorem finrank_roundedLine_bounds :
    (roundedDegree Q A.degree k + 1 - curveGenus B).toNat ≤
      Module.finrank ℂ (roundedLine A Q k).sections ∧
    Module.finrank ℂ (roundedLine A Q k).sections ≤ (roundedDegree Q A.degree k + 1).toNat := by
  simpa only [degree_roundedLine] using (roundedLine A Q k).finrank_bounds

theorem finrank_roundedLine_le_linear :
    Module.finrank ℂ (roundedLine A Q k).sections ≤
      (⌈rationalDegree Q A.degree⌉₊ + 1) * (k + 1) := by
  exact (finrank_roundedLine_bounds A Q k).2.trans (roundedDimension_le Q A.degree k)

theorem finrank_roundedLine_of_neg (hd : rationalDegree Q A.degree < 0) (hk : 0 < k) :
    Module.finrank ℂ (roundedLine A Q k).sections = 0 := by
  apply Nat.eq_zero_of_le_zero
  calc
    Module.finrank ℂ (roundedLine A Q k).sections ≤ (roundedDegree Q A.degree k + 1).toNat :=
      (finrank_roundedLine_bounds A Q k).2
    _ = 0 := roundedDimension_of_neg Q A.degree k hd hk

theorem one_lt_finrank_roundedLine_of_pos (hd : 0 < rationalDegree Q A.degree) :
    1 < Module.finrank ℂ
      (roundedLine A Q (commonDenominator Q * (curveGenus B + 1))).sections := by
  have hpos : 0 < (clearedLine A Q).degree := (degree_clearedLine_pos_iff A Q).mpr hd
  have hone : 1 ≤ (clearedLine A Q).degree := by omega
  have hh := (roundedLine A Q (commonDenominator Q * (curveGenus B + 1))).degree_add_one_sub_genus_le_finrank
  rw [degree_roundedLine_mul] at hh
  push_cast at hh
  have hg : (0 : ℤ) ≤ (curveGenus B : ℤ) := Int.natCast_nonneg _
  have hr : (1 : ℤ) < (Module.finrank ℂ
      (roundedLine A Q (commonDenominator Q * (curveGenus B + 1))).sections : ℤ) := by
    nlinarith
  exact_mod_cast hr

end ComplexGeometry.CurveDivisor
