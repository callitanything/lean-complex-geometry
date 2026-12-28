module

public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Jacobian of a triangular map of the complex plane

A holomorphic shear along the second coordinate does not change the
determinant. This covers affine maps and resonant polynomial shears.
-/

public section

namespace ComplexGeometry

theorem jacobian_triangular (a b c : ℂ) {g : ℂ → ℂ} {z : ℂ × ℂ}
    (hg : DifferentiableAt ℂ g z.1) :
    jacobian (fun w : ℂ × ℂ ↦ (a * w.1 + b, c * w.2 + g w.1)) z = a * c := by
  let L₁ : (ℂ × ℂ) →L[ℂ] ℂ := a • ContinuousLinearMap.fst ℂ ℂ ℂ
  let L₂ : (ℂ × ℂ) →L[ℂ] ℂ := c • ContinuousLinearMap.snd ℂ ℂ ℂ +
    (fderiv ℂ g z.1).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have h₁ : HasFDerivAt (fun w : ℂ × ℂ ↦ a * w.1 + b) L₁ z :=
    (hasFDerivAt_fst.const_mul a).add_const b
  have h₂ : HasFDerivAt (fun w : ℂ × ℂ ↦ c * w.2 + g w.1) L₂ z :=
    (hasFDerivAt_snd.const_mul c).add (hg.hasFDerivAt.comp z hasFDerivAt_fst)
  have hd := (h₁.prodMk h₂).fderiv
  unfold jacobian
  rw [hd]
  change LinearMap.det (L₁.prod L₂).toLinearMap = a * c
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr, L₁, L₂]

end ComplexGeometry
