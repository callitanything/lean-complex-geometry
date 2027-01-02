module

public import ComplexGeometryHRR.SurfaceDetFiber
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ANNS.ChapterIII.ComplexTangent

@[expose] public section

/-! The determinant pairing under an arbitrary two-dimensional change of basis. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle Matrix
open ANNS.ChapterIII.ComplexTangent
open scoped Matrix TensorProduct

/-- The two-dimensional alternating pairing changes by the determinant. -/
theorem determinant_pairing_change (J : Matrix (Fin 2) (Fin 2) ℂ) (v w : H 2) :
    (J *ᵥ v) 0 * (J *ᵥ w) 1 - (J *ᵥ v) 1 * (J *ᵥ w) 0 =
      J.det * (v 0 * w 1 - v 1 * w 0) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

end IndexInterop
