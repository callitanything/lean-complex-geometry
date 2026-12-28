/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Circle/Degree.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path

import TauCeti.Analysis.Normed.Module.Normalize

/-!
# The degree of a loop and the angle swept by a path in the circle

A loop `γ` in the unit circle `Circle`, based at `x`, lifts along the universal covering
`Circle.exp : ℝ → Circle`, `t ↦ e^{it}`, to a continuous angle function `θ : [0, 1] → ℝ` with
`exp (θ t) = γ t` (Mathlib's path lifting, `IsCoveringMap.liftPath`). Since the loop is closed,
`θ 1 - θ 0` is an integer multiple of `2π`, and since two continuous lifts of the same map differ
by a constant, this integer does not depend on the lift. It is the **degree** (or winding number)
`Circle.degree γ` of the loop: the number of times it runs counterclockwise around the circle.

The degree is characterized by any one continuous lift (`Circle.sub_eq_degree_mul` and
`Circle.degree_eq_of_sub_eq`), which is how it is computed in practice. It is invariant under
homotopies through loops, whose basepoint may move (`Circle.degree_eq_of_homotopy`), in particular
under homotopies of based loops (`Circle.degree_eq_of_homotopic`). It is additive under the
concatenation (`Circle.degree_trans`) and the pointwise product (`Circle.degree_mul`) of loops,
because angle functions concatenate and add, and reversing a loop negates it
(`Circle.degree_symm`). Raising a loop pointwise to the `n`-th power multiplies its degree by `n`
(`Circle.degree_map_pow`, and `Circle.degree_map_zpow` for integer powers), and inverting it
pointwise negates its degree (`Circle.degree_inv`). The degree of a monomial
`t ↦ x(t) ^ a * y(t) ^ b` in the coordinates of a loop of the torus is `a deg x + b deg y`
(`Circle.degree_eq_of_forall_eq_zpow_mul_zpow`).
A loop that avoids a point has degree zero, so two loops that are never antipodal have the same
degree (`Circle.degree_eq_of_forall_ne_neg`). In particular, the loop of directions `z t / ‖z t‖`
of a family of complex numbers keeps its degree under perturbations of `z` smaller than `‖z‖`
(`Circle.degree_eq_of_norm_sub_lt`), the dog-on-a-leash principle.

The degree is the integer that Tau Ceti's identification
`Circle.fundamentalGroupMulEquiv : π₁(Circle, x) ≃* Multiplicative ℤ` assigns to the class of the
loop (`Circle.fundamentalGroupMulEquiv_fromPath`); the lift description is what makes it computable
and gives its invariance under free homotopies, changes of basepoint
(`Circle.degree_symm_trans_trans`) and pointwise products. It is the invariant through
which the Maslov index of a loop of totally real subspaces is defined.

More generally, a path `γ` from `x` to `y`, not necessarily closed, has a well-defined **swept
angle** `Circle.angleChange γ = θ 1 - θ 0`, for any continuous lift `θ`. Its exponential is
`y / x`, it is `2π` times the degree on loops, and it is additive under concatenation and pointwise
products, odd under reversal and pointwise inversion, and invariant under homotopies fixing the
endpoints. It is the
continuous part of the Maslov index of a path of Lagrangian frames.
The same angle for an unbundled map `w : I → Circle` is `Circle.sweptAngle w`, set to `0` when
`w` is not continuous, so that it can be defined before continuity is proved.

## Main declarations

* `Circle.degree`: the degree of a loop in the circle.
* `Circle.sub_eq_degree_mul`: every continuous lift `θ` of a loop satisfies
  `θ 1 - θ 0 = degree γ * (2 * π)`.
* `Circle.degree_eq_of_homotopy`: the degree is invariant under free homotopies of loops.
* `Circle.degree_eq_of_homotopy_div_norm`: the loops of directions of the two ends of a
  homotopy of closed curves in `ℂ` avoiding `0` have the same degree.
* `Circle.eq_zero_of_homotopy_div_norm_exp`: a curve whose direction turns uniformly through a
  multiple `a` of a full turn is homotopic away from `0` to a curve of constant direction only if
  `a = 0`.
* `Circle.degree_symm_trans_trans`: the degree is invariant under change of basepoint.
* `Circle.degree_trans`, `Circle.degree_symm`: the degree of a concatenation of loops is the sum
  of the degrees, and reversing a loop negates its degree.
* `Circle.degree_mul`: the degree of a pointwise product of loops is the sum of the degrees.
* `Circle.degree_map_pow`: the pointwise `n`-th power of a loop has `n` times its degree.
* `Circle.expLoop`, `Circle.degree_expLoop`: the loop `t ↦ exp(2πit)`, going once
  counterclockwise around the circle, has degree `1`.
* `Circle.degree_eq_of_forall_eq_pow`: for `a`, `b` of the same sign the loop `t ↦ (z / ‖z‖)ⁿ`,
  `z = a cos 2πt + i b sin 2πt`, has degree `n`.
* `Circle.degree_inv`: the pointwise inverse of a loop has the opposite degree.
* `Circle.degree_map_zpow`: the pointwise `n`-th power of a loop, for an integer `n`, has `n`
  times its degree.
* `Circle.degree_eq_of_forall_eq_zpow_mul_zpow`: the loop `t ↦ x(t) ^ a * y(t) ^ b` built from a
  loop `(x, y)` of the torus has degree `a deg x + b deg y`.
* `Circle.degree_congr`: loops agreeing pointwise have the same degree.
* `Circle.degree_eq_zero_of_forall_ne`: a loop avoiding a point of the circle has degree `0`.
* `Circle.degree_eq_of_forall_ne_neg`: two loops that are never antipodal have the same degree.
* `Circle.degree_eq_of_norm_sub_lt`: the loops of directions of two families `z` and `w` of complex
  numbers with `‖z t - w t‖ < ‖w t‖` have the same degree.
* `Circle.exists_lift`: every path in the circle has a continuous lift through `Circle.exp`.
* `Circle.angleChange`: the angle swept by a path in the circle.
* `Circle.angleChange_eq_sub`: it is `θ 1 - θ 0` for every continuous lift `θ`.
* `Circle.angleChange_eq_of_homotopy`, `Circle.angleChange_eq_of_homotopic`: it is invariant
  under homotopies along which the quotient of the endpoints is constant, in particular under
  those fixing the endpoints.
* `Circle.angleChange_trans`, `Circle.angleChange_mul`: it is additive under concatenation and
  pointwise products; the corresponding laws of the degree are derived from these.
* `Circle.angleChange_eq_add_of_halves`: it is the sum of the angles swept by the two halves of
  the path.
* `Circle.sweptAngle`: the angle swept by a map `I → Circle`, `0` unless it is continuous, with
  `Circle.sweptAngle_eq_sub`, `Circle.sweptAngle_const`, `Circle.sweptAngle_mul` and
  `Circle.sweptAngle_comp_symm`.
* `Circle.exists_forall_eq_add_of_exp_eq`: on a preconnected space, two continuous lifts of the
  same map through `Circle.exp` differ by a constant.
* `Circle.exists_int_forall_eq_add_of_exp_eq`: on a preconnected space, two continuous lifts of
  the same map through `Circle.exp` differ by a constant integer multiple of `2π`.
* `IsPreconnected.exists_forall_sub_eq_of_coe_eq`: two real functions continuous on a preconnected
  set and equal there in `Real.Angle` differ by a constant on it.
-/

public section

open Real
open scoped unitInterval

namespace Circle

/-! ### The angle swept by a path -/

/-! ### The angle swept by a map from the interval -/

/-! ### Laws of the degree -/

/-- The loop `t ↦ exp(2πit)` at `1`, going once counterclockwise around the unit circle. -/
noncomputable def expLoop : Path (1 : Circle) 1 where
  toFun t := exp (2 * π * t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

@[simp]
theorem expLoop_apply (t : I) : expLoop t = exp (2 * π * t) :=
  (rfl)

/-! ### Loops that avoid a point -/

end Circle
