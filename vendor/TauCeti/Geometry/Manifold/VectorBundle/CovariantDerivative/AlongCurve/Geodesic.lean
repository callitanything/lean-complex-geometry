/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/AlongCurve/Geodesic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration

/-!
# Geodesics of a connection

A curve `γ` is a *geodesic* of a covariant derivative `∇` on the tangent bundle when its velocity
is parallel along it: its covariant acceleration `D_t γ'` vanishes.  This file introduces that
predicate for an arbitrary connection `cov` on `TM`, with no metric, torsion or regularity
hypothesis on `cov`, and develops the part of its API that uses only the acceleration.

The predicate is stated *within* a parameter set `s`: a geodesic segment on a closed interval and
a geodesic on an open interval or on all of the parameter field are the same notion at different
values of `s`.  The velocity `TauCeti.Manifold.curveVelocityWithin` and the acceleration
`CovariantDerivative.accelerationWithin` are then read within `s`, and the predicate carries
`UniqueDiffOn 𝕜 s`, under which these derivatives within `s` are determined by the curve, and the
`C²` regularity of `γ` on `s`, under which the chart reading `u'' + Γ (u', u')` of the
acceleration is one between honest derivatives.

The predicate asserts the equation and nothing else: it is independent of whether solutions exist
or are unique, which depends on the regularity of the connection's Christoffel maps.  Like the
covariant acceleration it is built on, it is stated for a finite-dimensional model space.

The Riemannian geodesics `TauCeti.Manifold.IsGeodesicCurveOn` are the geodesics of the
Levi-Civita connection of a Riemannian metric
(`TauCeti.Manifold.isGeodesicCurveOn_iff_isGeodesicOn`), and a connection compatible with a
nondegenerate metric `g` of any signature keeps `g(γ', γ')` constant along its geodesics
(`CovariantDerivative.IsGeodesicOn.apply_curveVelocityWithin_self_eq`).

## Main definitions and results

* `CovariantDerivative.IsGeodesicOn`: `γ` is a geodesic of `cov` on the parameter set `s`.
* `CovariantDerivative.isGeodesicOn_iff_chart`: **the geodesic equation in a chart**, the
  second-order equation `u'' + Γ (u', u') = 0` for the curve read in the extended chart at its
  current point.
* `CovariantDerivative.isGeodesicOn_iff_of_isOpen`: on an open parameter set the equation is the
  unrestricted one; `CovariantDerivative.isGeodesicOn_univ_iff` is the all-time case.
* `CovariantDerivative.isGeodesicOn_const`: constant curves are geodesics.
* `CovariantDerivative.IsGeodesicOn.congr`: the predicate depends only on the values of the curve
  on `s`, and `CovariantDerivative.IsGeodesicOn.congr_covariantDerivative` only on the action of
  the connection on vector fields differentiable along the curve.
* `CovariantDerivative.IsGeodesicOn.comp_affine` and `CovariantDerivative.IsGeodesicOn.mono`:
  geodesics are preserved by affine changes of parameter and by restriction.
* `CovariantDerivative.IsGeodesicOn.alongCurveWithin_smul_curveVelocityWithin`: along a geodesic,
  `D_t (f γ') = f' γ'`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3: geodesics of the Levi-Civita connection of a metric of any signature.
* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963, Ch. III:
  geodesics of an affine connection.
* The affine reparametrization argument follows `ParallelReparametrization.lean` in the Apache-2.0
  [`frenzymath/Poincare-Conjecture`](https://github.com/frenzymath/Poincare-Conjecture)
  repository, revision `24f32e4d600878bfaac6bc2f2f9324175571c321`, as adapted for Riemannian
  geodesics in `TauCeti/Geometry/Manifold/Riemannian/Geodesic/Reparametrization.lean`.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {γ : 𝕜 → M} {s u : Set 𝕜} {t : 𝕜}

variable (cov γ s) in
/-- **A geodesic of a connection on a parameter set**: a `C²` curve whose covariant acceleration
within `s`, for the connection `cov` on the tangent bundle, vanishes at every parameter of `s`.

The covariant acceleration is `CovariantDerivative.accelerationWithin`, the derivative along the
curve of the velocity `TauCeti.Manifold.curveVelocityWithin`, both taken within `s`. -/
structure IsGeodesicOn : Prop where
  /-- The parameter set has unique derivatives.  Without this the derivatives within `s` are not
  determined by the curve, and the geodesic equation does not say what it should. -/
  uniqueDiffOn : UniqueDiffOn 𝕜 s
  /-- A geodesic is `C²` on its parameter set, so the two derivatives in its chart equation are
  genuine derivatives within `s`. -/
  contMDiffOn : ContMDiffOn 𝓘(𝕜, 𝕜) I 2 γ s
  /-- **The geodesic equation**: the covariant acceleration vanishes at every parameter of `s`. -/
  accelerationWithin_eq_zero : ∀ r ∈ s, accelerationWithin cov γ s r = 0

/-! ### The geodesic equation in a chart -/

/-! ### Open parameter sets -/

/-! ### Constant curves -/

variable (cov) in
/-- **A constant curve is a geodesic** of every connection, on every parameter set with unique
derivatives. -/
theorem isGeodesicOn_const (hs : UniqueDiffOn 𝕜 s) (x : M) :
    cov.IsGeodesicOn (fun _ : 𝕜 ↦ x) s where
  uniqueDiffOn := hs
  contMDiffOn := contMDiffOn_const
  accelerationWithin_eq_zero r _ := accelerationWithin_const cov x s r

/-! ### Changes of parameter -/

/-- A geodesic remains a geodesic after the affine change of parameter `t ↦ a * t + b`, provided
that map carries the new parameter set into the original one.  The case `a = 0` is included and
gives a constant curve. -/
theorem IsGeodesicOn.comp_affine (h : cov.IsGeodesicOn γ s) (a b : 𝕜)
    (hu : UniqueDiffOn 𝕜 u) (hmaps : MapsTo (fun t : 𝕜 ↦ a * t + b) u s) :
    cov.IsGeodesicOn (γ ∘ fun t : 𝕜 ↦ a * t + b) u where
  uniqueDiffOn := hu
  contMDiffOn := h.contMDiffOn.comp (by fun_prop : ContDiffOn 𝕜 2 _ u).contMDiffOn hmaps
  accelerationWithin_eq_zero t ht := by
    have hderiv : EqOn (derivWithin (fun r : 𝕜 ↦ a * r + b) u) (fun _ ↦ a) u := fun r hr ↦
      ((hasDerivAt_const_mul a).add_const b).hasDerivWithinAt.derivWithin (hu r hr)
    -- By the chain rule for the acceleration, the reparametrized acceleration is `a²` times the
    -- original one, since the affine map has vanishing second derivative.
    rw [accelerationWithin_comp_of_contDiffOn cov γ h.uniqueDiffOn h.contMDiffOn hu
        (by fun_prop) hmaps ht,
      derivWithin_congr hderiv (hderiv ht), derivWithin_fun_const,
      h.accelerationWithin_eq_zero _ (hmaps ht)]
    simp

/-! ### Scalar multiples of the velocity -/

end CovariantDerivative
