/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/AlongCurve/Pullback.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The along-curve derivative of a pulled-back vector field

`CovariantDerivative.alongCurveWithin` differentiates a tangent field along a curve by the
moving-chart formula `v' + Γ(v, u')` of
`TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/AlongCurve/Basic.lean`, which reads
the curve and the field in the chart centred at the current point.  This file identifies that
formula for a field which is *pulled back* from an ambient vector field, `V t = X (γ t)`: there
the formula returns `∇_{γ'(t)} X`, the ambient covariant derivative of `X` in the direction of the
velocity of `γ`.  This is do Carmo 2.2(c), one of the properties characterising `D/dt` together
with the linearity and Leibniz laws of `AlongCurve/Basic.lean`; it also makes the formula chart
independent on pulled-back fields.

The identification is proved in an arbitrary chart, not only in the moving one: for any `x` whose
chart contains `γ t`, the coordinate formula computed in the chart at `x` is the reading of
`∇_{γ'(t)} X` in the tangent-bundle trivialization at `x`.  Transporting back therefore gives the
same tangent vector for every such `x`.

The velocity of the curve is carried by a `HasMFDerivWithinAt` hypothesis, in the
`ContinuousLinearMap.smulRight 1 w` form used by Mathlib's integral-curve API, so that no junk
value can leak in; `CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin` restates the
result for the canonical velocity `TauCeti.Manifold.curveVelocityWithin`.

The chart computation of this file also specializes to the *velocity field* `t ↦ γ' t` of the
curve, which is not pulled back from an ambient vector field: reading it in a chart returns the
derivative of the chart reading of the curve, so the moving-chart formula becomes the classical
second-order expression `u'' + Γ (u', u')`.  `AlongCurve/Acceleration.lean` builds the covariant
acceleration of the curve on this computation.

## Main results

* `TauCeti.Manifold.derivWithin_extChartAt_comp`: the derivative of a curve read in the chart at
  `x` is the reading of its velocity in the tangent-bundle trivialization at `x`, with
  `TauCeti.Manifold.sectionCoord_curveVelocityWithin_eventuallyEq` its eventual-equality form for
  the velocity field.
* `TauCeti.Manifold.contDiffWithinAt_sectionCoord_curveVelocityWithin`: a `C^(n + 1)` curve has a
  `C^n` coordinate velocity field; its `C²` differentiability specializations are
  `TauCeti.Manifold.differentiableWithinAt_sectionCoord_curveVelocityWithin` and
  `TauCeti.Manifold.differentiableAt_sectionCoord_curveVelocity`, with
  `ContMDiffAt.differentiableAt_sectionCoord_curveVelocity` for regularity at a single parameter.
* `TauCeti.Manifold.derivWithin_sectionCoord_pullback`: the derivative of the coordinate reading
  of a pulled-back field is the reading of the flat frame derivative in the direction of the
  velocity.
* `CovariantDerivative.alongCurveInChartWithin_pullback`: the coordinate formula in the chart at
  `x`, for a pulled-back field, is the reading of `∇_{γ'(t)} X`.
* `CovariantDerivative.alongCurveWithin_pullback` and
  `CovariantDerivative.alongCurve_pullback`: the along-curve derivative of a pulled-back field is
  `∇_{γ'(t)} X`, within a parameter set and unrestricted.
* `CovariantDerivative.symmL_alongCurveInChartWithin_pullback`: on pulled-back fields the
  coordinate formula is chart independent -- reading it in any chart around `γ t` and transporting
  back gives the moving-chart value.
* `CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin`: the same identification with
  the velocity written as `TauCeti.Manifold.curveVelocityWithin`.
* `CovariantDerivative.alongCurveInChartWithin_curveVelocityWithin`: the coordinate formula for the
  velocity field of the curve is `u'' + Γ (u', u')`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhauser, 1992, Ch. 2, Proposition 2.2(c).
* The moving-chart operator characterized here was informed by
  `formalized-sources/DoCarmo/DoCarmoLib/Riemannian/Connection/CovariantDerivativeAlong.lean` in
  the Apache-2.0 [`frenzymath/Poincare-Conjecture`](https://github.com/frenzymath/Poincare-Conjecture)
  repository at revision `24f32e4d600878bfaac6bc2f2f9324175571c321`.
-/

public section

open Bundle Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

variable (γ : 𝕜 → M) (X : Π y : M, TangentSpace I y)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- The derivative of a curve read in the chart centred at `x`, taken within a parameter set with
a unique derivative there, is the reading of the velocity of the curve in the tangent-bundle
trivialization at `x`.  The chart need not be the one centred at the current point of the
curve. -/
theorem derivWithin_extChartAt_comp {x : M} {s : Set 𝕜} {t : 𝕜} {w : TangentSpace I (γ t)}
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hu : UniqueDiffWithinAt 𝕜 s t)
    (hγ : HasMFDerivAt[s] γ t (ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) w)) :
    derivWithin (extChartAt I x ∘ γ) s t =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 (γ t) w := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)]
  exact (hasDerivWithinAt_comp_curve (mdifferentiableAt_extChartAt hx) hγ).derivWithin hu

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- Along a curve differentiable within `s`, the coordinate reading of the velocity field in the
tangent-bundle trivialization centred at `x` is the derivative within `s` of the curve read in the
extended chart at `x`, at every nearby parameter of `s` at which the curve is still in that
chart. -/
theorem sectionCoord_curveVelocityWithin_eventuallyEq {x : M} {s : Set 𝕜} {t : 𝕜}
    (hγ : MDifferentiableOn 𝓘(𝕜, 𝕜) I γ s) (ht : t ∈ s)
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    sectionCoord 𝕜 (F := E) γ (curveVelocityWithin I γ s) x =ᶠ[𝓝[s] t]
      derivWithin (extChartAt I x ∘ γ) s := by
  have hbase : ∀ᶠ r in 𝓝[s] t, γ r ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    (hγ t ht).continuousWithinAt.preimage_mem_nhdsWithin
      ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx)
  filter_upwards [hbase, self_mem_nhdsWithin] with r hr hrs
  by_cases hu : UniqueDiffWithinAt 𝕜 s r
  · rw [sectionCoord_apply, derivWithin_extChartAt_comp γ hr hu
      (hasMFDerivWithinAt_curveVelocityWithin (hγ r hrs))]
  · -- Without a unique derivative both sides take the junk value `0`.
    rw [sectionCoord_apply, curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hu, map_zero,
      derivWithin_zero_of_not_uniqueDiffWithinAt hu]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- If a curve is `C^(n + 1)` on a parameter set with unique derivatives, then the coordinate
reading of its velocity in any tangent-bundle chart containing the current point is `C^n` there.
This is the regularity step which makes the derivative in the along-curve formula an honest
second derivative when the curve is `C²`. -/
theorem contDiffWithinAt_sectionCoord_curveVelocityWithin {n : ℕ∞ω} [IsManifold I (n + 1) M]
    {x : M} {s : Set 𝕜}
    {t : 𝕜} (hs : UniqueDiffOn 𝕜 s) (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I (n + 1) γ s)
    (ht : t ∈ s) (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    ContDiffWithinAt 𝕜 n (sectionCoord 𝕜 (F := E) γ (curveVelocityWithin I γ s) x) s t := by
  have hchart : ContDiffWithinAt 𝕜 (n + 1) (extChartAt I x ∘ γ) s t :=
    ((contMDiffWithinAt_iff_target_of_mem_source
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).mp (hγ t ht)).2
      |>.contDiffWithinAt
  have hderiv : ContDiffWithinAt 𝕜 n (derivWithin (extChartAt I x ∘ γ) s) s t :=
    hchart.derivWithin hs le_rfl ht
  exact hderiv.congr_of_eventuallyEq_of_mem
    (sectionCoord_curveVelocityWithin_eventuallyEq γ
      (hγ.mdifferentiableOn (by simp)) ht hx) ht

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- The coordinate reading of the within-set velocity of a `C²` curve is differentiable within
the parameter set. -/
theorem differentiableWithinAt_sectionCoord_curveVelocityWithin [IsManifold I 2 M]
    {x : M} {s : Set 𝕜} {t : 𝕜} (hs : UniqueDiffOn 𝕜 s)
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 2 γ s) (ht : t ∈ s)
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    DifferentiableWithinAt 𝕜
      (sectionCoord 𝕜 (F := E) γ (curveVelocityWithin I γ s) x) s t := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := 2) (by norm_num)
  have hγ' : ContMDiffOn 𝓘(𝕜, 𝕜) I ((1 : ℕ∞ω) + 1) γ s := by
    simpa only [show (1 : ℕ∞ω) + 1 = 2 by norm_num] using hγ
  exact (contDiffWithinAt_sectionCoord_curveVelocityWithin γ hs hγ' ht hx)
    |>.differentiableWithinAt (by norm_num)

end TauCeti.Manifold

namespace CovariantDerivative

open TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

variable (cov : _root_.CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
  (γ : 𝕜 → M) (X : Π y : M, TangentSpace I y)

/-! ### The velocity field of the curve -/

/-- The moving-chart coordinate formula applied to the velocity field of the curve is the classical
second-order expression `u'' + Γ (u', u')`, for `u` the curve read in the extended chart at `x`.
The chart need not be the one centred at the current point of the curve. -/
theorem alongCurveInChartWithin_curveVelocityWithin {x : M} {s : Set 𝕜} {t : 𝕜}
    (hγ : MDifferentiableOn 𝓘(𝕜, 𝕜) I γ s) (ht : t ∈ s)
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    alongCurveInChartWithin cov γ (curveVelocityWithin I γ s) s x t =
      derivWithin (derivWithin (extChartAt I x ∘ γ) s) s t +
        christoffelMap (Module.finBasis 𝕜 E)
          (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x).baseSet)) (γ t)
          (derivWithin (extChartAt I x ∘ γ) s t) (derivWithin (extChartAt I x ∘ γ) s t) := by
  have hEq := sectionCoord_curveVelocityWithin_eventuallyEq γ hγ ht hx
  have hpoint : sectionCoord 𝕜 (F := E) γ (curveVelocityWithin I γ s) x t =
      derivWithin (extChartAt I x ∘ γ) s t := hEq.self_of_nhdsWithin ht
  rw [alongCurveInChartWithin_apply, hEq.derivWithin_eq hpoint, hpoint]

end CovariantDerivative
