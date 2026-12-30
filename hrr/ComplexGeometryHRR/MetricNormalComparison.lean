module

public import ComplexGeometryHRR.MetricExteriorParity

@[expose] public section

/-! The metric comparison reduces to the standard exterior comparison
in every pointwise normal frame, without making a continuous choice. -/
noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree ComplexGeometry.DolParityTransition ExteriorAlgebra Matrix
open scoped Matrix

variable {n r : ℕ}

theorem metricExterior_normal (G B : Mat n) (hB : pull G B = 1)
    (a : ExteriorAlgebra ℂ (H n)) :
    back B (metricExterior G (ExteriorAlgebra.map B.mulVecLin a)) = metricExterior 1 a := by
  rw [metricExterior_pull, hB]

theorem metricColumns_normal (G B : Mat n) (hB : pull G B = 1)
    (a : ExteriorAlgebra ℂ (H n)) (c : Fin r → ℂ) :
    columnPull (1 : Matrix (Fin r) (Fin r) ℂ) B
      (metricColumns G (ExteriorAlgebra.map B.mulVecLin a) c) = metricColumns 1 a c := by
  have h := (metricColumns_pull G B (1 : Matrix (Fin r) (Fin r) ℂ) a c).symm
  simpa only [Matrix.one_mulVec, hB] using h
