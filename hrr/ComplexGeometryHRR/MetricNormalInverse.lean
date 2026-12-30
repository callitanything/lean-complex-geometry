module

public import ComplexGeometryHRR.MetricGlobalIso
public import ComplexGeometryHRR.MetricNormalComparison

@[expose] public section

/-! Pointwise normal-frame comparison with the inverse tangent change. -/
noncomputable section
namespace IndexInterop
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree ComplexGeometry.DolParityCoordinates ComplexGeometry.DolParityTransition
open Matrix ExteriorAlgebra
open scoped Matrix

variable {n r : ℕ}

theorem metricColumns_normal_inverse (G B : Mat n) (hB : pull G B = 1)
    (a : ExteriorAlgebra ℂ (H n)) (c : Fin r → ℂ) :
    backColumns B (metricColumns G a c) =
      metricColumns 1 (ExteriorAlgebra.map B⁻¹.mulVecLin a) c := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_pull_one hB)
  have hl : Function.LeftInverse B.mulVecLin B⁻¹.mulVecLin := by
    intro v
    change B *ᵥ (B⁻¹ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hu, Matrix.one_mulVec]
  have ha : ExteriorAlgebra.map B.mulVecLin (ExteriorAlgebra.map B⁻¹.mulVecLin a) = a :=
    ((ExteriorAlgebra.leftInverse_map_iff (f := B⁻¹.mulVecLin) (g := B.mulVecLin)).mpr hl) a
  have h := metricColumns_normal G B hB (ExteriorAlgebra.map B⁻¹.mulVecLin a) c
  rw [ha, columnPull_oneCoeff] at h
  exact h
