module

public import ComplexGeometryHRR.MetricExteriorNatural
public import ComplexGeometry.Analysis.Dolbeault.ColumnTransition

@[expose] public section

/-! The naturality equation also holds after a simultaneous change
of frame of an arbitrary finite-dimensional coefficient space. -/
noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree ComplexGeometry.DolParityTransition ExteriorAlgebra Matrix
open scoped ComplexConjugate Matrix

variable {n m r s : ℕ}

def metricColumns (G : Mat n) (x : ExteriorAlgebra ℂ (H n)) (c : Fin r → ℂ) :
    Fin r → Alg n := fun k ↦ c k • metricExterior G x

theorem metricColumns_pull (G : Mat n) (J : Matrix (Fin n) (Fin m) ℂ)
    (C : Matrix (Fin s) (Fin r) ℂ) (x : ExteriorAlgebra ℂ (H m)) (c : Fin r → ℂ) :
    metricColumns (pull G J) x (C *ᵥ c) =
      columnPull C J (metricColumns G (ExteriorAlgebra.map J.mulVecLin x) c) := by
  ext i
  simp only [metricColumns, columnPull, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
    metricExterior_pull, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
