/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/IntegralCurve/Monotone.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Monotonicity of functions along integral curves

Let `γ` be an integral curve of a vector field `v` on a manifold, and `f` a real function,
differentiable along `γ`, with `df(v) ≤ 0` along `γ`. Then `f` never increases along `γ`. If
moreover `df(v) < 0` at `γ s`, then `f` drops strictly below `f (γ s)` at every later time, with no
further sign condition at the later points.

These are the monotonicity statements behind the deformation of sublevels along descending
vector fields, which are allowed to vanish away from the region being deformed.

If instead `df(v) = 0` along an integral curve defined on a preconnected set of times, then
`f` is constant along it. This is the conservation statement behind first integrals of a vector
field. More generally, a map `g` into a normed space with `dg(v)` equal to a constant vector
`c` along the curve moves affinely, `g (γ t) = g (γ t₀) + (t - t₀) • c`: in coordinates
straightening `v` to a constant field, its integral curves are straight lines. The same constancy
holds for a map `g` into another manifold with `dg(v) = 0` along an integral curve on an open
preconnected set of times: the curve then stays in one fibre of `g`. Conversely, if `g` is
constant along an integral curve near a time, then `dg(v) = 0` at the point of the curve at that
time.

On a boundaryless manifold modelled on a Banach space, local integral curves of a `C¹` field pass
through every point, so a function differentiable at a point, and keeping its value there along
every integral curve of the field on an open interval through that point, is stationary along the
field there (`TauCeti.mvfderiv_apply_eq_zero_of_forall_isMIntegralCurveOn`). Together with the
constancy statement, this characterizes the first integrals of a `C¹` vector field: the functions
with `df(v) = 0` are exactly those constant along its integral curves
(`TauCeti.forall_mvfderiv_apply_eq_zero_iff_forall_isMIntegralCurveOn`).

If `df(v) > 0` is only known at the points of `γ` on a level `f⁻¹(c)`, then `γ` crosses that level
only upwards: once `f (γ a) ≥ c`, it stays in `{f > c}` at every later time, and once
`f (γ b) ≤ c`, it was in `{f < c}` at every earlier time. This is how the trajectories of a vector
field pointing out of a domain `{f ≤ c}` along its boundary are shown never to re-enter it.

Finally, an integral curve along which the vector field vanishes does not move at all: it is a
constant curve. On a Hausdorff manifold it suffices that the field vanishes at one point of the
curve and is `C¹` there, by uniqueness of integral curves. This holds for integral curves on any
preconnected set of times, including those with an endpoint such as `[0, ∞)`: a forward trajectory
starting at an equilibrium stays there.

Comparing with constant curves, a curve on a preconnected parameter set whose velocity vanishes
whenever it lies in an open set `U` stays at the point where it first meets `U`
(`IsPreconnected.apply_eq_of_hasMFDerivWithinAt_zero`). Hence a chord of time-dependent vector
fields vanishing on `U`, from `L₀` to `L₁`, never meets `U` when `L₀` and `L₁` have no common
point in `U` (`IsOpen.apply_notMem_of_hasMFDerivWithinAt_of_eq_zero`). This is how a Hamiltonian
chord is shown to stay out of a region on which its Hamiltonian vector fields vanish.

## Main declarations

* `IsMIntegralCurve.antitone_comp`: `f` is antitone along `γ`.
* `IsMIntegralCurve.lt_of_mvfderiv_apply_lt_zero`: `f` strictly decreases along `γ` after a time
  at which `df(v) < 0`.
* `IsMIntegralCurve.antitone_comp_of_ne_zero`,
  `IsMIntegralCurve.lt_of_mvfderiv_apply_lt_zero_of_ne_zero`: the same for a `C¹` field, with `f`
  differentiable and `df(v) ≤ 0` only where `v ≠ 0`.
* `IsMIntegralCurveOn.strictAntiOn_comp`: `f` strictly decreases along an integral curve on a
  convex set of times when `df(v) < 0` along `γ` at its interior times.
* `IsMIntegralCurveOn.apply_eq_add_smul_of_mvfderiv_apply_eq`: a map `g` into a normed space
  moves affinely along `γ` when `dg(v)` is constant along it.
* `IsMIntegralCurveOn.apply_eq_of_mvfderiv_apply_eq_zero`: `f` is constant along `γ` when
  `df(v) = 0` along it.
* `IsMIntegralCurveOn.apply_eq_of_mfderiv_apply_eq_zero`: a manifold-valued map `g` is constant
  along `γ` when `dg(v) = 0` along it.
* `IsMIntegralCurveAt.mfderiv_apply_eq_zero_of_eventuallyEq_const`: `dg(v) = 0` along `γ` where
  `g` is constant along `γ`.
* `TauCeti.mvfderiv_apply_eq_zero_of_forall_isMIntegralCurveOn`: `df(v) = 0` at `x` when `f`
  keeps the value `f x` along every integral curve through `x` of the field `v`, `C¹` at `x`.
* `TauCeti.forall_mvfderiv_apply_eq_zero_iff_forall_isMIntegralCurveOn`: `df(v) = 0` everywhere
  exactly when `f` is constant along every integral curve of the `C¹` field `v` on an open interval.
* `IsMIntegralCurveOn.lt_apply_of_le_apply`, `IsMIntegralCurveOn.apply_lt_of_apply_le`: `γ` crosses
  a level of `f` only upwards when `df(v) > 0` along that level.
* `IsMIntegralCurve.apply_eq_of_forall_eq_zero`: an integral curve along which the vector field
  vanishes is constant.
* `IsMIntegralCurveOn.apply_eq_of_eq_zero` and `IsMIntegralCurve.apply_eq_of_eq_zero`: an integral
  curve through a zero of the field, at which the field is `C¹`, is constant.
* `IsPreconnected.apply_eq_of_hasMFDerivWithinAt_zero`: a curve whose velocity vanishes in an open
  set `U` stays at the point where it meets `U`.
* `IsOpen.apply_notMem_of_hasMFDerivWithinAt_of_eq_zero`: a chord of vector fields vanishing on an
  open set `U`, between two sets without common point in `U`, never meets `U`.
-/

public section

open Filter Set
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {f : M → ℝ}

namespace IsMIntegralCurve

/-- **Monotonicity along an integral curve.** If `f` is differentiable along an integral curve `γ`
of `v` and `df(v) ≤ 0` along `γ`, then `f` is antitone along `γ`. -/
theorem antitone_comp (hγ : IsMIntegralCurve γ v)
    (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hvf : ∀ t, mvfderiv I f (γ t) (v (γ t)) ≤ 0) : Antitone (f ∘ γ) :=
  antitone_of_hasDerivAt_nonpos
    (fun t ↦ TauCeti.Manifold.hasDerivAt_comp_curve (hf t) (hγ t)) hvf

end IsMIntegralCurve

/-! ### Curves whose velocity vanishes in an open set -/

namespace IsMIntegralCurveOn

variable {s : Set ℝ} {c a b : ℝ}

end IsMIntegralCurveOn

namespace IsMIntegralCurveAt

end IsMIntegralCurveAt

namespace TauCeti

end TauCeti
