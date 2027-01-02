module

public import ComplexGeometryHRR.ConstantTensorIso
import AtiyahSinger.Algebra.ExteriorTopology

@[expose] public section

/-! The fixed Euclidean exterior and coefficient comparison. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open ComplexGeometry.DolbeaultSymbol ComplexGeometry.DolParityCoordinates
open scoped TensorProduct
attribute [local instance] exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace

variable {n r : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (δ : ZMod 2) (e : F ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r δ.val)

def constantDisplayLinear :
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ ⊗[ℂ] (Fin r → ℂ)) ≃ₗ[ℂ] F :=
  (TensorProduct.congr
    (exteriorParityLinearEquiv (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearEquiv δ)
    (LinearEquiv.refl ℂ _)).trans
  ((TensorProduct.comm ℂ _ _).trans
    ((coefficientColumns n r δ).trans
      ((exteriorColumns n r δ).trans
        ((parityCoordinates (ZMod.val_lt δ)).symm.trans e.toLinearEquiv.symm))))
