module

public import ComplexGeometryHRR.MetricExteriorFamilyInverse
public import ComplexGeometry.Analysis.Dolbeault.ExteriorComparison

@[expose] public section

/-! Compatibility of metric factorization with tangent-coordinate maps. -/
noncomputable section
namespace IndexInterop
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree ComplexGeometry.DolbeaultSymbol ExteriorAlgebra

variable {U : Type} [AddCommGroup U] [Module ℂ U] {n : ℕ}

theorem metricExterior_factor_comp (G : Mat n) (f : U →ₗ[ℂ] H n)
    (a : ExteriorAlgebra ℂ U) :
    antiExterior n (ExteriorAlgebra.map (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearMap
      (ExteriorAlgebra.map ((metricDual G).comp f) a)) =
      metricExterior G (ExteriorAlgebra.map f a) := by
  rw [← metricExterior_factor]
  congr 1
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rfl
