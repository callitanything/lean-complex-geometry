module

public import ComplexGeometry.Analysis.Dolbeault.ColumnTransition
public import ANNS.ChapterIII.UnitaryNormalForm
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ANNS.ChapterIII.BigradedWords

@[expose] public section

/-! The metric-induced antiholomorphic exterior map is natural for
arbitrary complex coordinate changes, without choosing normal frames. -/
noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree ExteriorAlgebra Matrix
open scoped ComplexConjugate Matrix

variable {n m : ℕ}

/-- The row of antiholomorphic covector coefficients induced by the metric. -/
def metricDual (G : Mat n) : H n →ₗ[ℂ] H n := G.vecMulLinear

/-- Pulling back the metric agrees with pulling back its covector row. -/
theorem metricDual_pull (G : Mat n) (J : Matrix (Fin n) (Fin m) ℂ) (u : H m) :
    metricDual (pull G J) u = (metricDual G (J *ᵥ u)) ᵥ* (J.map (starRingEnd ℂ)) := by
  change u ᵥ* pull G J = ((J *ᵥ u) ᵥ* G) ᵥ* J.map (starRingEnd ℂ)
  rw [pull_eq, ← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]
  rfl

/-- The metric row, included in the antiholomorphic block. -/
def metricLetter (G : Mat n) : H n →ₗ[ℂ] Letters n :=
  (letter .anti).comp (metricDual G)

/-- The metric-induced algebra map on all exterior degrees. -/
def metricExterior (G : Mat n) : ExteriorAlgebra ℂ (H n) →ₐ[ℂ] Alg n :=
  ExteriorAlgebra.map (metricLetter G)
