module

public import ComplexGeometryHRR.MetricCliffordNatural
public import ComplexGeometryHRR.HermitianCoreMetric
public import ANNS.ChapterIII.NormalizeMetric
public import ANNS.ChapterIII.UnitaryNormalForm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Sheaves.Init

@[expose] public section

/-! A normalizing matrix identifies the actual Hermitian metric with
the standard Euclidean metric, with the inverse in the tangent direction. -/
noncomputable section
namespace IndexInterop
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ComplexGeometry.DolbeaultSymbol Matrix
open scoped Matrix ComplexOrder

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem normal_isometry (G B : Mat n) (hG : G.PosDef) (hB : pull G B = 1) :
    letI := (tangentMatrixCore G hG).toNormedAddCommGroup
    letI := InnerProductSpace.ofCore (tangentMatrixCore G hG).toCore
    ∀ u v : H n,
      inner ℂ ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm (B⁻¹ *ᵥ u))
        ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm (B⁻¹ *ᵥ v)) = inner ℂ u v := by
  let := (tangentMatrixCore G hG).toNormedAddCommGroup
  let := InnerProductSpace.ofCore (tangentMatrixCore G hG).toCore
  intro u v
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_pull_one hB)
  have hp := h_pull G B (B⁻¹ *ᵥ v) (B⁻¹ *ᵥ u)
  rw [hB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec, Matrix.one_mulVec] at hp
  change inner ℂ ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm (B⁻¹ *ᵥ u))
    ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm (B⁻¹ *ᵥ v)) = OneOne.h G v u
  rw [← hp, OneOne.h_matrix]
  simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
