module

public import ComplexGeometryHRR.MetricNormalIsometry

@[expose] public section

/-! The Clifford boundary is preserved by every pointwise normal frame. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ComplexGeometry.DolbeaultSymbol Matrix
open scoped Matrix ComplexOrder

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem normalExterior_clifford (G B : Mat n) (hG : G.PosDef) (hB : pull G B = 1) (δ : ZMod 2) :
    letI := (tangentMatrixCore G hG).toNormedAddCommGroup
    letI := InnerProductSpace.ofCore (tangentMatrixCore G hG).toCore
    ∀ (v : H n) (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ),
      normalExterior B (δ + 1) (cliffordSymbolParity v δ a) =
        cliffordSymbolParity
          ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm (B⁻¹ *ᵥ v)) δ (normalExterior B δ a) := by
  let := (tangentMatrixCore G hG).toNormedAddCommGroup
  let := InnerProductSpace.ofCore (tangentMatrixCore G hG).toCore
  intro v a
  apply Subtype.ext
  change ExteriorAlgebra.map ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearMap.comp B⁻¹.mulVecLin)
      (cliffordSymbolParity v δ a).val = cliffordSymbol _ _
  exact exterior_cliffordParity_natural _ (normal_isometry G B hG hB) δ v a
