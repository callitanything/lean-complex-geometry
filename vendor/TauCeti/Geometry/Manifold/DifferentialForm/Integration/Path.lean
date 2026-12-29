/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/Integration/Path.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import TauCeti.AlgebraicTopology.Singular.DirectedUnion
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Geometry.Manifold.ContMDiff.Prod
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.VectorField.Regularity
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Integration of one-forms along curves

The integral of a `1`-form `φ` on a manifold `M` along a curve `γ : ℝ → M` over the oriented
interval `a..b` is the interval integral of `φ` evaluated on the velocity of `γ`,

`∫_γ φ = ∫ t in a..b, φ (γ t) (γ' t)`,

where the velocity `TauCeti.Manifold.curveVelocity I γ t` is the manifold derivative of `γ` on
the unit vector. Equivalently, it is the interval integral of the pullback `γ^* φ`, a `1`-form on
`ℝ`, evaluated on the unit vector (`TauCeti.pathIntegral_eq_integral_mpullback`). For a
real-valued form and `a < b`, it is the canonical oriented integral over `[a, b]` of the pullback
of `φ` along `γ` (`TauCeti.integralTopForm_mpullback_Icc_eq_pathIntegral`).

Line integrals are the basic tool for detecting de Rham cohomology classes in degree one. The
integral of the differential of a `C¹` function is its endpoint difference
(`TauCeti.pathIntegral_mextDeriv_ofFunction`, `TauCeti.pathIntegral_mextDeriv`), so exact forms
integrate to zero around closed curves (`TauCeti.pathIntegral_eq_zero_of_mem_exactForms`). The
integral is invariant under `C¹` reparametrization (`TauCeti.pathIntegral_comp`), changes sign
when the curve is reversed (`TauCeti.pathIntegral_comp_sub_left`), is additive under
concatenation of curves (`TauCeti.pathIntegral_curveConcat`), is natural under pullback
(`TauCeti.pathIntegral_mpullback`), and only depends on the values of the form along the curve
(`TauCeti.pathIntegral_congr`) and on the curve away from the endpoints
(`TauCeti.pathIntegral_congr_of_eqOn_uIoo`).

Along a map `i : N → M` pulling `φ` back to the differential of `f`, the line integral of `φ` along
`i ∘ c` is the change of `f` along `c` (`TauCeti.pathIntegral_comp_eq_sub_of_mpullback_eq`). For a
family of such maps `i s` with primitives `f s`, along a curve `s ↦ i s (c s)` moving with the
family, the change of `f s (c s)` acquires a correction: the integral of the moving-primitive term
`φ(∂_s i) - ∂_s f` (`TauCeti.movingPrimitiveTerm`,
`TauCeti.pathIntegral_eq_sub_add_integral_movingPrimitiveTerm`). This is how the boundary of a
Floer strip contributes to its energy when the boundary Lagrangians move.

## Main declarations

* `TauCeti.pathIntegral φ γ a b`: the integral of the `1`-form `φ` along `γ` from `a` to `b`.
* `TauCeti.continuousAt_apply_curveVelocity` and
  `TauCeti.IsSmoothForm.continuous_apply_curveVelocity`: the integrand is continuous at every
  parameter where the curve is `C¹` and the form is continuous at the point of the curve, so for
  a continuous form along a `C¹` curve it is continuous.
* `TauCeti.pathIntegral_mextDeriv_ofFunction` and `TauCeti.pathIntegral_mextDeriv`: the
  fundamental theorem of calculus for line integrals.
* `TauCeti.pathIntegral_eq_zero_of_mem_exactForms`: exact `1`-forms integrate to zero around
  closed `C¹` curves.
* `TauCeti.pathIntegral_eq_sum_of_eqOn`: decomposition into integrable pieces, with
  `TauCeti.intervalIntegrable_apply_curveVelocity_of_contMDiffOn` providing integrability from
  regularity within each closed piece and continuity of the form along it.
* `TauCeti.Manifold.IsPiecewiseContMDiffOn.intervalIntegrable_apply_curveVelocity`: integrability
  along piecewise `C¹` curves.
* `Function.Periodic.pathIntegral_add_eq`: the integral over a period is independent of its origin.
* `TauCeti.pathIntegral_comp`, `TauCeti.pathIntegral_comp_of_contDiff`: invariance under `C¹`
  reparametrization.
* `TauCeti.pathIntegral_curveConcat`: additivity under concatenation of curves.
* `TauCeti.exists_contMDiff_loop_pathIntegral_eq_sub`: two smooth curves with common endpoints
  form a smooth loop whose line integral is the difference of theirs.
* `TauCeti.pathIntegral_mpullback`: naturality under pullback.
* `TauCeti.movingPrimitiveTerm` and `TauCeti.pathIntegral_eq_sub_add_integral_movingPrimitiveTerm`:
  the fundamental theorem of calculus along a moving family of maps with exact pullbacks.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 11, section
  *Line Integrals*.
-/

public section

noncomputable section

open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral of a `1`-form `φ` along a curve `γ : ℝ → M` over the oriented interval `a..b`:
the interval integral of `φ` evaluated on the velocity of `γ`. -/
def pathIntegral (φ : RoughForm I M F 1) (γ : ℝ → M) (a b : ℝ) : F :=
  ∫ t in a..b, φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t

/-- The line integral is the interval integral of the form on the velocity of the curve. -/
theorem pathIntegral_def (φ : RoughForm I M F 1) (γ : ℝ → M) (a b : ℝ) :
    pathIntegral φ γ a b = ∫ t in a..b, φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t :=
  (rfl)

/-- The line integral is the interval integral of the pullback of the form to the parameter
line, evaluated on the unit vector. -/
theorem pathIntegral_eq_integral_mpullback (φ : RoughForm I M F 1) (γ : ℝ → M) (a b : ℝ) :
    pathIntegral φ γ a b = ∫ t in a..b, mpullback 𝓘(ℝ, ℝ) I γ φ t fun _ ↦ 1 := by
  rw [pathIntegral_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Manifold.curveVelocity_apply]
  -- the unit tangent vector of the parameter line is the real number `1`
  exact (mpullback_apply γ φ t _).symm

/-! ### The interval of integration -/

/-! ### Linearity in the form -/

/-! ### Periodic curves -/

section Continuous

variable [IsManifold I 1 M]

end Continuous

/-! ### Naturality -/

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']

end Pullback

/-! ### The fundamental theorem of calculus -/

section FTC

variable [CompleteSpace F]

/-- **The fundamental theorem of calculus for line integrals.** The line integral of the
differential of a `C¹` function along a `C¹` curve is the difference of the values of the
function at the endpoints. -/
theorem pathIntegral_mextDeriv_ofFunction {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    pathIntegral (mextDeriv (RoughForm.ofFunction I f)) γ a b = f (γ b) - f (γ a) := by
  have hfγ : ContDiff ℝ 1 (f ∘ γ) := contMDiff_iff_contDiff.mp (hf.comp hγ)
  have hd (t : ℝ) : HasDerivAt (f ∘ γ) (mextDeriv (RoughForm.ofFunction I f) (γ t)
      fun _ ↦ Manifold.curveVelocity I γ t) t := by
    rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    exact Manifold.hasDerivAt_comp_curve ((hf (γ t)).mdifferentiableAt one_ne_zero)
      (Manifold.hasMFDerivAt_curveVelocity ((hγ t).mdifferentiableAt one_ne_zero))
  have hderiv : deriv (f ∘ γ) = fun t ↦ mextDeriv (RoughForm.ofFunction I f) (γ t)
      fun _ ↦ Manifold.curveVelocity I γ t := funext fun t ↦ (hd t).deriv
  rw [pathIntegral_def]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) ?_
  rw [← hderiv]
  exact hfγ.continuous_deriv_one.intervalIntegrable a b

/-- **The fundamental theorem of calculus for line integrals**, for a `C¹` form `ψ` of degree
zero: the line integral of `dψ` along a `C¹` curve is the difference of the values of `ψ` at the
endpoints. -/
theorem pathIntegral_mextDeriv [IsManifold I 1 M] {ψ : RoughForm I M F 0}
    (hψ : IsSmoothForm I 1 ψ) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    pathIntegral (mextDeriv ψ) γ a b = ψ (γ b) 0 - ψ (γ a) 0 := by
  rw [RoughForm.eq_ofFunction ψ, isSmoothForm_ofFunction_iff] at hψ
  have h := pathIntegral_mextDeriv_ofFunction hψ hγ a b
  rwa [← RoughForm.eq_ofFunction] at h

end FTC

/-! ### Families of maps with exact pullbacks -/

section Family

variable {N : Type*}

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

variable [CompleteSpace F]

end Family

/-! ### Comparison with oriented interval integration -/

end TauCeti
