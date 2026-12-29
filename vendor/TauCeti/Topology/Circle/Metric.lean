/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Circle/Metric.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The chord and the arc on a circle

Mathlib's `Circle` carries both a metric, from the inclusion into `ℂ`, and an arc-length API:
`Circle.exp` parametrizes it by angles and `Circle.angleDiff x y` is the length of the arc running
counterclockwise from `x` to `y`. This file relates the two, comparing the *chord* `dist x y` with
the *arc* separating `x` from `y` in both directions, and transports the chord formula along the
translation and real scaling that carry `Circle.exp` to Mathlib's `circleMap ζ ρ`. It also records
the chord with one endpoint allowed *off* the circle — the distance from a point of `circleMap ζ ρ`
to an arbitrary point of the plane, which is the law of cosines — and reads off from that law when
such a point lies in a disc `ball c r`, whose centre `c` is unrelated to the centre `ζ` of the
circle.

## Main results

* `TauCeti.exists_arccos_sub_arccos_eq` — two circles satisfying the law of cosines meet in the
  upper half-plane with the prescribed difference of radius-vector arguments.
* `TauCeti.exp_mul_I_sub_exp_mul_I` — the polar form of the chord: the half-angle sine rotated a
  quarter turn past the midpoint direction.
* `TauCeti.dist_circleExp_eq_two_mul_abs_sin` — the chord subtended by an arc of angle `θ` of the
  unit circle has length `2 * |sin (θ / 2)|`.
* `TauCeti.dist_circleMap_eq_two_mul_abs_sin` — its form for the circle `circleMap ζ ρ` of arbitrary
  centre and radius, where the chord between the angles `θ` and `θ'` has length
  `2 * |ρ| * |sin ((θ - θ') / 2)|`, and
  `TauCeti.dist_circleMap_eq_two_mul_sin_abs`, the same formula with the sign of the angular
  difference cleared, valid for angles at most a full turn apart.
* `TauCeti.dist_circleMap_le_dist_circleMap_of_abs_sub_le` — within half a turn that chord grows
  with the angular gap, so the distance to a fixed point of the circle is unimodal along it, and
  `TauCeti.ordConnected_inter_setOf_dist_circleMap_lt` — consequently a ball meets an arc of
  angular width at most `π` in a set of angles that is order connected.
* `TauCeti.abs_mul_abs_sub_le_pi_div_two_mul_dist_circleMap` — conversely, Jordan's inequality
  bounds the arc `|ρ| |θ - θ'|` within half a turn by `π / 2` times the chord, so
  `TauCeti.antilipschitzWith_domRestrict_circleMap` — `circleMap ζ ρ` with `ρ ≠ 0` is
  inverse-Lipschitz on any set of angles of width at most `π`, and
  `TauCeti.exists_abs_sub_lt_and_circleMap_eq_of_mem_sphere_of_dist_lt` — a point of the circle
  closer than the radius to the point at angle `θ` lies at an angle within `π / 2` of `θ`.
* `TauCeti.preimage_circleMap_ball_inter_Icc` — for `0 < r ≤ 2ρ`, the angles within half a turn
  of `φ` that `circleMap c ρ` sends into the ball of radius `r` about its point at `φ` form the
  open interval of half-width `2 arcsin (r / (2ρ))` about `φ`.
* `TauCeti.exists_mem_Ioo_circleMap_eq_and_abs_sub_lt_of_mem_ball_circleMap_image_Ioo` — the
  inverse comparison on an arc that does not wrap: a point of the arc close enough to a fixed
  point of it is the image of a
  nearby angle, so closeness in the plane is closeness in angle.
* `TauCeti.dist_circleMap_sq` — the law of cosines: the point of `circleMap ζ ρ` at angle `θ` is at
  distance `ρ ^ 2 + dist ζ c ^ 2 - 2 * ρ * dist ζ c * cos (θ - arg (c - ζ))`, squared, from an
  arbitrary point `c` of the plane.
* `TauCeti.circleMap_mem_ball_iff_sq` and `TauCeti.circleMap_mem_closedBall_iff_sq` — that law
  compared with `r ^ 2`: when the point at angle `θ` lies in the disc `ball c r`, respectively in
  `closedBall c r`.
* `TauCeti.circleMap_mem_ball_of_mem_Icc` — since the criterion sees the angle only through
  `cos (θ - arg (c - ζ))`, the angles it admits form an arc: it holds throughout an interval of
  angles inside a period centred at `arg (c - ζ)` as soon as it holds at both ends.
* `TauCeti.lipschitzWith_one_circleExp` and `TauCeti.diam_circleExp_image_Icc_le` — the chord is at
  most the arc, so an arc of angles of length `b - a` has image of diameter at most `b - a`, and
  `TauCeti.diam_range_circlePath_le` — the same bound for Mathlib's arc `Circle.path x y`, whose
  angle is `Circle.angleDiff x y`.
* `TauCeti.min_angleDiff_le_pi_div_two_mul_dist` — the shorter of the two arcs joining two points of
  the circle has length at most `π / 2` times their distance.

## The argument

The first two are Mathlib's estimates for the normalized chord `‖exp (I * θ) - 1‖`, read off the
factorization `exp a - exp b = (exp (a - b) - 1) * exp b`: the chord formula is
`Complex.norm_exp_I_mul_ofReal_sub_one` and the Lipschitz bound is
`Real.norm_exp_I_mul_ofReal_sub_one_le`, so neither is derived from the other. The converse
comparison `TauCeti.min_angleDiff_le_pi_div_two_mul_dist` is Jordan's inequality `Real.mul_le_sin`
applied to the chord formula; it is the direction that turns a hypothesis about the ambient metric
into a bound on an arc, and so the one a transport argument such as
`TauCeti/Topology/JordanCurve/SmallArc.lean` consumes.
-/

public section

/-- The distance on `Circle` is the distance of the underlying complex numbers. `Circle` is a
plain definition whose metric is transferred from the subtype `Submonoid.unitSphere ℂ`, so this
is `Subtype.dist_eq` seen through that definition. -/
theorem Circle.dist_eq_norm_coe_sub (z w : Circle) : dist z w = ‖(z : ℂ) - w‖ := by
  rw [← Complex.dist_eq]
  exact Subtype.dist_eq _ _

namespace TauCeti

open Metric Set

open scoped Real

/-- The chord of the circle between the angles `a` and `b`, normalized to the chord from angle
`a - b` to angle `0`, which is the quantity Mathlib's `Complex.norm_exp_I_mul_ofReal_sub_one` and
`Real.norm_exp_I_mul_ofReal_sub_one_le` describe. -/
private lemma dist_circleExp_eq_norm_exp_sub_one (a b : ℝ) :
    dist (Circle.exp a) (Circle.exp b) = ‖Complex.exp (Complex.I * (a - b : ℝ)) - 1‖ := by
  have hsplit : Circle.exp a = Circle.exp (a - b) * Circle.exp b := by
    rw [← Circle.exp_add]
    ring_nf
  have hfactor : ((Circle.exp a : ℂ) - (Circle.exp b : ℂ)) =
      ((Circle.exp (a - b) : ℂ) - 1) * (Circle.exp b : ℂ) := by
    rw [hsplit, Circle.coe_mul]
    ring
  rw [Circle.dist_eq_norm_coe_sub, hfactor, norm_mul, Circle.norm_coe, mul_one, Circle.coe_exp,
    mul_comm ((a - b : ℝ) : ℂ) Complex.I]

/-- **The chord is at most the arc**: `Circle.exp` is `1`-Lipschitz. -/
theorem lipschitzWith_one_circleExp : LipschitzWith 1 Circle.exp :=
  LipschitzWith.mk_one fun a b => by
    rw [Real.dist_eq, dist_circleExp_eq_norm_exp_sub_one, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le

end TauCeti
