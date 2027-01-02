module

public import ComplexGeometryHRR.SurfaceEulerChern
public import ComplexGeometryHRR.CocycleKClass
import Mathlib.RingTheory.PicardGroup
public import ANNS.ChapterIII.DualCoefficients

@[expose] public section

/-! The determinant pairing in the fixed two-dimensional model. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle Matrix
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped TensorProduct

/-- The quarter-turn on a two-dimensional coordinate column. -/
def determinantRotation : H 2 ≃ₗ[ℂ] H 2 where
  toFun v := ![-v 1, v 0]
  invFun v := ![v 1, -v 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' z v := by ext i; fin_cases i <;> simp

/-- Contract a tangent vector with a top covector in the standard frame. -/
def determinantFiberEquiv : (H 2 ⊗[ℂ] ℂ) ≃ₗ[ℂ] Module.Dual ℂ (H 2) :=
  (TensorProduct.rid ℂ (H 2)).trans
    (determinantRotation.trans ((Dual.pack 2).symm.toLinearEquiv.trans
      LinearMap.toContinuousLinearMap.symm))

theorem determinantFiberEquiv_tmul (v w : H 2) (a : ℂ) :
    determinantFiberEquiv (v ⊗ₜ[ℂ] a) w = a * (v 0 * w 1 - v 1 * w 0) := by
  change (Dual.pack 2).symm (determinantRotation (a • v)) w = _
  have hh := Dual.pack_apply ((Dual.pack 2).symm (determinantRotation (a • v))) w
  rw [ContinuousLinearEquiv.apply_symm_apply] at hh
  rw [← hh]
  simp [determinantRotation, dotProduct, Fin.sum_univ_two]
  ring

end IndexInterop
