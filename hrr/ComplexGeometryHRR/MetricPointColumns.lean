module

public import ComplexGeometryHRR.MetricExteriorParity
public import ComplexGeometryHRR.MetricLocalBijective
public import ComplexGeometryHRR.CoefficientTensor

@[expose] public section

/-! Pointwise parity and coefficient comparison without a normal frame. -/
noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree ComplexGeometry.DolbeaultSymbol ExteriorAlgebra
open scoped TensorProduct ComplexOrder

variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

def exteriorParityLinearEquiv (e : U ≃ₗ[ℂ] V) (δ : ZMod 2) :
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ U) δ ≃ₗ[ℂ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) δ where
  toFun x := ⟨ExteriorAlgebra.map e.toLinearMap x.val,
    exteriorMap_evenOdd e.toLinearMap δ x.val x.property⟩
  invFun x := ⟨ExteriorAlgebra.map e.symm.toLinearMap x.val,
    exteriorMap_evenOdd e.symm.toLinearMap δ x.val x.property⟩
  left_inv x := by
    apply Subtype.ext
    exact ((ExteriorAlgebra.leftInverse_map_iff (f := e.toLinearMap) (g := e.symm.toLinearMap)).mpr
      (fun v ↦ e.symm_apply_apply v)) x.val
  right_inv x := by
    apply Subtype.ext
    exact ((ExteriorAlgebra.leftInverse_map_iff (f := e.symm.toLinearMap) (g := e.toLinearMap)).mpr
      (fun v ↦ e.apply_symm_apply v)) x.val
  map_add' x y := Subtype.ext (map_add (ExteriorAlgebra.map e.toLinearMap) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (ExteriorAlgebra.map e.toLinearMap) c x.val)

variable {n r : ℕ}

def metricDualEuclideanEquiv (G : Mat n) (hG : G.PosDef) : H n ≃ₗ[ℂ] Euclidean n :=
  (LinearEquiv.ofBijective (metricDual G)
    ⟨Matrix.vecMul_injective_of_isUnit hG.isUnit,
      LinearMap.injective_iff_surjective.mp (Matrix.vecMul_injective_of_isUnit hG.isUnit)⟩).trans
        (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearEquiv

def metricPointColumns (G : Mat n) (hG : G.PosDef) (δ : ZMod 2) :
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ ⊗[ℂ] (Fin r → ℂ)) ≃ₗ[ℂ]
      paritySpace n r δ :=
  (TensorProduct.comm ℂ _ _).trans
    ((TensorProduct.congr (LinearEquiv.refl ℂ _) (exteriorParityLinearEquiv (metricDualEuclideanEquiv G hG) δ)).trans
      ((coefficientColumns n r δ).trans (exteriorColumns n r δ)))

theorem metricPointColumns_pure (G : Mat n) (hG : G.PosDef) (δ : ZMod 2)
    (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ) (c : Fin r → ℂ) :
    (metricPointColumns (r := r) G hG δ (a ⊗ₜ[ℂ] c)).val = metricColumns G a.val c := by
  funext j
  change antiExterior n ((c j • exteriorParityLinearEquiv (metricDualEuclideanEquiv G hG) δ a).val) = _
  change antiExterior n (c j • ExteriorAlgebra.map (metricDualEuclidean G) a.val) = _
  rw [map_smul]
  rw [metricExterior_factor]
  rfl
