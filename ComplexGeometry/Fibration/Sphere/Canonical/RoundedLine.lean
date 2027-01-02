module

import ComplexGeometry.Curve.Sphere.LineBundle.Picard
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDimension
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLineDegree

/-!
# The complete degree formula on the sphere without a chosen exponent
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle CurveDivisor

variable {ι : Type*} (A : LineCocycle ℂ RiemannSphere ι)
  (Q : Function.locallyFinsupp RiemannSphere ℚ) (k : ℕ)

theorem finrank_roundedLine :
    Module.finrank ℂ (roundedLine A Q k).sections =
      (roundedDegree Q A.degree k + 1).toNat := by
  rw [finrank_eq_degree_add_one, degree_roundedLine]

theorem isTrivial_clearedLine_iff :
    (clearedLine A Q).IsTrivial ↔ rationalDegree Q A.degree = 0 := by
  rw [isTrivial_iff_degree_eq_zero, degree_clearedLine_zero_iff]

theorem finrank_roundedLine_of_zero_degree (h : rationalDegree Q A.degree = 0) :
    Module.finrank ℂ (roundedLine A Q k).sections =
      if commonDenominator Q ∣ k then 1 else 0 := by
  rw [finrank_roundedLine]
  exact roundedDimension_of_zero Q A.degree k h

theorem one_lt_finrank_clearedLine_iff :
    1 < Module.finrank ℂ (clearedLine A Q).sections ↔ 0 < rationalDegree Q A.degree := by
  rw [← degree_clearedLine_pos_iff A Q, finrank_eq_degree_add_one]
  constructor <;> intro h <;> omega

end ComplexGeometry.RiemannSphere
