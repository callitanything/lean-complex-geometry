/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/FDeriv/Det/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Trace

/-!
# Smoothness and derivatives of the determinant

The determinant of a square matrix over a nontrivially normed field is a continuous multilinear
map of its rows. Its differential at every matrix, including singular matrices, is the sum of
row replacements, or equivalently Jacobi's adjugate formula:

`D det (A) H = trace (adjugate A * H)`.

At an invertible matrix this is `det A * trace (A⁻¹ * H)`, and at the identity it is `trace H`.
The matrix determinant is smooth, the matrix index may be empty, and none of the matrix
results require the field to be complete. The determinant of a continuous linear endomorphism
of a normed space is also smooth, and in finite dimension its derivative at an invertible `A` with
inverse `B` is `H ↦ det A * trace (B ∘ H)`; these results assume a complete field.

The multilinear proof generalizes the real determinant calculus in the
[KLS formalization](https://github.com/human-ai-mathematics/kls-lean/blob/9cde7938fc09cd017519c7c8a498bee99c12f717/formalization/FunctionalInequalities/Analysis/Matrix/DeterminantDerivative.lean).
It uses `ContinuousMultilinearMap.hasFDerivAt` and the algebraic identity
`Matrix.sum_det_updateRow_eq_trace_adjugate_mul`.

The normed structure on matrices is Mathlib's `L∞` operator norm, available through
`open scoped Matrix.Norms.Operator`.

## Main results

* `Matrix.contDiff_det`: the matrix determinant is smooth without scalar completeness.
* `ContinuousLinearMap.contDiff_det`: the determinant of a continuous linear endomorphism
  of a normed space is smooth over a complete field (it is the constant `1` in infinite
  dimension).
* `ContinuousLinearMap.contDiff_coordDet`: the determinant `ContinuousLinearMap.coordDet` of an
  operator between finite-dimensional spaces of equal rank is smooth in the operator.
* `ContinuousLinearMap.hasFDerivAt_det_one`, `ContinuousLinearMap.hasFDerivAt_det_of_comp_eq_one`:
  Jacobi's formula for the determinant of continuous endomorphisms of a finite-dimensional space.
* `ContDiff.det_fderiv`: the Jacobian determinant of a smooth family of maps is smooth, with one
  derivative fewer.
* `ContDiff.mul_abs_det`: `f(w) |det D(w)|` is smooth when `D(w)` is invertible on the support
  of `f`.
* `Matrix.differentiable_det`: the determinant is differentiable at every matrix.
* `Matrix.fderiv_det_eq_sum_updateRow`: its differential is the sum of row replacements.
* `Matrix.fderiv_det_comp_eq_sum_updateRow`: the row-replacement chain rule for `det ∘ A`.
* `Matrix.fderiv_det_updateRow`: the row-replacement formula for a field with one row fixed.
* `Matrix.fderiv_det_apply_adjugate`: Jacobi's formula, including singular matrices.
* `Matrix.hasDerivAt_det_one_add_smul`: `t ↦ det (1 + t • B)` has derivative `trace B` at `0`.
* `Matrix.hasFDerivAt_det_one`: the derivative at the identity is the trace.
* `Matrix.hasFDerivAt_det`, `Matrix.fderiv_det_apply`: the inverse form at an invertible matrix.
-/

public section

open scoped Matrix Matrix.Norms.Operator ContDiff

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private noncomputable def detMultilinear :
    ContinuousMultilinearMap 𝕜 (fun _ : n => n → 𝕜) 𝕜 :=
  { (detRowAlternating : (n → 𝕜) [⋀^n]→ₗ[𝕜] 𝕜).toMultilinearMap with
    cont := by
      -- The alternating map acts on rows; expose its determinant expression for continuity.
      change Continuous (fun M : n → n → 𝕜 => (Matrix.of M).det)
      simp only [det_apply, Matrix.of_apply]
      fun_prop }

/-- The determinant is smooth, including at singular matrices. -/
@[fun_prop]
theorem contDiff_det {r : ℕ∞ω} : ContDiff 𝕜 r (det : Matrix n n 𝕜 → 𝕜) := by
  have h := (detMultilinear (n := n) (𝕜 := 𝕜)).contDiff.comp
    (ofContinuousLinearEquiv 𝕜 : (n → n → 𝕜) ≃L[𝕜] Matrix n n 𝕜).symm.contDiff (n := r)
  rwa [coe_ofContinuousLinearEquiv_symm] at h

end Matrix

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜]

omit [FiniteDimensional 𝕜 E] in
/-- The determinant of an endomorphism of a normed space is smooth. Over an infinite-dimensional
space it is the constant `1` by convention. -/
@[fun_prop]
theorem contDiff_det {r : ℕ∞ω} :
    ContDiff 𝕜 r (fun f : E →L[𝕜] E ↦ LinearMap.det (f : E →ₗ[𝕜] E)) := by
  by_cases hE : FiniteDimensional 𝕜 E
  swap
  · simpa [LinearMap.det_eq_one_of_not_module_finite hE] using contDiff_const
  have h := Matrix.contDiff_det (r := r).comp (toMatrixCLM (Module.finBasis 𝕜 E)).contDiff
  convert h using 2 with f
  exact (det_toMatrixCLM _ f).symm

end ContinuousLinearMap

/-- The product `f(w) |det D(w)|` of a smooth function `f` with the absolute determinant of a smooth
family `D` of endomorphisms of a real normed space is smooth if `D(w)` is invertible on the support
of `f`: near the support the determinant does not vanish, and away from it the product is `0`. -/
theorem ContDiff.mul_abs_det {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {f : X → ℝ} {D : X → F →L[ℝ] F}
    (hf : ContDiff ℝ n f) (hD : ContDiff ℝ n D) (hfD : ∀ w ∈ tsupport f, IsUnit (D w)) :
    ContDiff ℝ n fun w ↦ f w * |LinearMap.det (D w : F →ₗ[ℝ] F)| := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  by_cases hw : w ∈ tsupport f
  · have hdet : LinearMap.det (D w : F →ₗ[ℝ] F) ≠ 0 :=
      (LinearMap.isUnit_det _ ((hfD w hw).map ContinuousLinearMap.toLinearMapRingHom)).ne_zero
    exact hf.contDiffAt.mul ((ContinuousLinearMap.contDiff_det.comp hD).contDiffAt.abs hdet)
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with y hy
    simp [hy]
