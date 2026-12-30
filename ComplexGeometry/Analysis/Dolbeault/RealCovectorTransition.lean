module

public import ComplexGeometry.Analysis.Dolbeault.MetricTransition

/-! # Real covectors under holomorphic changes of coordinates -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Matrix Complex ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.Wirtinger
open ComplexGeometry.DolCoordinates ComplexGeometry.DolParityCoordinates
open scoped Classical ComplexConjugate Matrix ComplexOrder

namespace ComplexGeometry.DolParityTransition

variable {n : ℕ}

/-- The real differential is read covariantly under a holomorphic change. -/
theorem dualSide_comp (t : Side) (φ : H n → ℝ) (F : H n → H n) (z : H n)
    (hφ : DifferentiableAt ℝ (Complex.ofReal ∘ φ) (F z))
    (hF : DifferentiableAt ℂ F z) :
    dualSide t 1 (φ ∘ F) z = dualSide t (Jacobian.hol F z) φ (F z) := by
  funext i
  cases t with
  | hol =>
    change D ((Complex.ofReal ∘ φ) ∘ F) z ((1 : Mat n) *ᵥ OneOne.e i) =
      D (Complex.ofReal ∘ φ) (F z) (Jacobian.hol F z *ᵥ OneOne.e i)
    rw [one_mulVec, D_chain hφ hF, Jacobian.hol_mulVec]
  | anti =>
    change conj (D ((Complex.ofReal ∘ φ) ∘ F) z ((1 : Mat n) *ᵥ OneOne.e i)) =
      conj (D (Complex.ofReal ∘ φ) (F z) (Jacobian.hol F z *ᵥ OneOne.e i))
    rw [one_mulVec, D_chain hφ hF, Jacobian.hol_mulVec]

/-- Holomorphic coordinates of a real covector pull back with the Jacobian. -/
theorem dualSide_hol_matrix (J : Mat n) (φ : H n → ℝ) (z : H n) :
    dualSide .hol J φ z = (dualSide .hol 1 φ z) ᵥ* J := by
  funext i
  rw [dualSide_basis]
  simp [Bidegree.block, Matrix.vecMul, dotProduct]

/-- Antiholomorphic coordinates pull back with the conjugate Jacobian. -/
theorem dualSide_anti_matrix (J : Mat n) (φ : H n → ℝ) (z : H n) :
    dualSide .anti J φ z = conj ((conj (dualSide .anti 1 φ z)) ᵥ* J) := by
  funext i
  rw [dualSide_basis]
  simp [Bidegree.block, Matrix.vecMul, dotProduct, map_sum, map_mul]


/-- The metric symbol with the real differential of `φ` is compatible with
simultaneous coefficient and holomorphic-coordinate changes. -/
theorem realCovector_columnPull {r s : ℕ} (C : Matrix (Fin s) (Fin r) ℂ)
    (G : Mat n) (φ : H n → ℝ) (F : H n → H n) (z : H n)
    (hG : G.PosDef) (hJ : (Jacobian.hol F z).det ≠ 0)
    (hφ : DifferentiableAt ℝ (Complex.ofReal ∘ φ) (F z))
    (hF : DifferentiableAt ℂ F z) (v : Fin r → Alg n) :
    let J := Jacobian.hol F z
    columnPull C J (fun j ↦ metricSymbol G
      (dualSide .hol 1 φ (F z)) (dualSide .anti 1 φ (F z)) (v j)) =
      fun i ↦ metricSymbol (pull G J)
        (dualSide .hol 1 (φ ∘ F) z) (dualSide .anti 1 (φ ∘ F) z)
        (columnPull C J v i) := by
  dsimp only
  rw [dualSide_comp .hol φ F z hφ hF, dualSide_comp .anti φ F z hφ hF,
    dualSide_hol_matrix (Jacobian.hol F z) φ (F z),
    dualSide_anti_matrix (Jacobian.hol F z) φ (F z)]
  exact columnPull_metricSymbol C G (Jacobian.hol F z) hG hJ _ _ v


/-- Every real-linear covector satisfies the same transition law, without
requiring it to be the differential of a chosen global scalar function. -/
theorem realCovector_columnPull_linear {r s : ℕ} (C : Matrix (Fin s) (Fin r) ℂ)
    (G : Mat n) (ξ : H n →L[ℝ] ℝ) (F : H n → H n) (z : H n)
    (hG : G.PosDef) (hJ : (Jacobian.hol F z).det ≠ 0)
    (hF : DifferentiableAt ℂ F z) (v : Fin r → Alg n) :
    let J := Jacobian.hol F z
    columnPull C J (fun j ↦ metricSymbol G
      (dualSide .hol 1 ξ (F z)) (dualSide .anti 1 ξ (F z)) (v j)) =
      fun i ↦ metricSymbol (pull G J)
        (dualSide .hol 1 (ξ ∘ F) z) (dualSide .anti 1 (ξ ∘ F) z)
        (columnPull C J v i) := by
  exact realCovector_columnPull C G ξ F z hG hJ
    ((Complex.ofRealCLM.comp ξ).differentiableAt) hF v

end ComplexGeometry.DolParityTransition
