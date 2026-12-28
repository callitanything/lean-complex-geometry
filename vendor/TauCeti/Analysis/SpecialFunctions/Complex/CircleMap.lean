/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/SpecialFunctions/Complex/CircleMap.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Circles in annuli and punctured discs, arclength circles, and powers of circle maps

## Main results

* `TauCeti.circleMap_zero_one`: the unit circle about `0` is `θ ↦ e^{iθ}`.
* `TauCeti.circleMap_zero_one_two_pi_mul`: at the angle `2π s` it is `e^{2πi s}`.
* `TauCeti.circleMap_neg_pi`: a circle takes the same value at the angles `-π` and `π`.
* `TauCeti.norm_circleMap_sub_center`: the circle of radius `R ≥ 0` about `c` has distance `R`
  from `c`.
* `TauCeti.one_sub_mul_circleMap_ne_zero`: a scaled circle subtracted from `1` avoids zero
  whenever its radius after scaling differs from `1`.
* `TauCeti.circleMap_norm_arg`, `TauCeti.circleMap_norm_sub_arg_sub`: polar coordinates about
  `c`, so every point `w` is `circleMap c ‖w - c‖ (arg (w - c))`.
* `TauCeti.hasDerivAt_circleMap_radius`: along the ray at angle `θ`, the radius derivative of
  `circleMap c R θ` is `e^{iθ}`.
* `TauCeti.deriv_deriv_circleMap`: the second derivative of `circleMap c R` is `θ ↦ -R e^{iθ}`.
* `TauCeti.circleMap_mem_setOf_le_norm_sub_le`: a circle of radius `r ∈ [a, b]`, `0 ≤ a`, about
  `z₀` lies in the closed annulus `a ≤ |z - z₀| ≤ b`.
* `TauCeti.circleMap_mem_closedBall_diff_ball`: the same inclusion, with the annulus written as
  `closedBall z₀ b \ ball z₀ a`.
* `TauCeti.mul_abs_sin_le_norm_circleMap_sub`: the point at angle `θ` of the circle of radius `r`
  about `c` keeps distance at least `r |sin ((θ - arg (w - c)) / 2)|` from any point `w`.
* `TauCeti.norm_circleMap_sub_rpow_le`: hence, on circles of radius `s ≥ ρ > 0`, a nonpositive
  power of the distance to `w` is at most `ρ ^ q |sin ((θ - arg (w - c)) / 2)| ^ q`.
* `TauCeti.circleMap_im`: the imaginary part of `circleMap c r θ` is `c.im + r sin θ`.
* `TauCeti.im_le_circleMap_im_iff`: for `r > 0` and `θ ∈ (-π, π]`, the point at angle `θ` of the
  circle of radius `r` about `z₀` lies in the closed upper half-plane above `z₀` exactly when
  `θ ∈ [0, π]`.
* `TauCeti.isClosed_upperHalfAnnulus`: the closed upper half of the annulus `a ≤ |z - z₀| ≤ b` is
  closed.
* `TauCeti.circleMap_mem_upperHalfAnnulus`: for `θ ∈ [0, π]`, the point at angle `θ` of a circle
  of radius `r ∈ [a, b]`, `0 ≤ a`, about `z₀` lies in the closed upper half of the annulus.
* `TauCeti.circleMap_mem_ball_diff_singleton`: the circle of radius `r < R` about `z₀` lies in the
  punctured disc of radius `R`.
* `TauCeti.hasDerivAt_circleMap_div`: the circle of radius `R` parametrized by arclength,
  `s ↦ c + R e^{i s / R}`, has unit velocity `e^{i s / R} i`.
* `TauCeti.contDiff_circleMap_zpow`: the integer powers `θ ↦ (R e^{iθ}) ^ k` are smooth.
* `AnalyticOnNhd.contDiff_comp_circleMap`: a function complex analytic near a circle is smooth along
  its angle parametrization.
* `ContinuousOn.continuous_uncurry_circleMap`: a function jointly continuous on a product of two
  circles pulls back along the two angle parametrizations to a continuous function on `ℝ × ℝ`.
* `TauCeti.norm_circleMap_sub_mul_norm_circleMap_sub_conj`: the distances from `e^{iθ}` to
  `e^{iφ}` and to `e^{-iφ}` multiply to `2 |cos φ - cos θ|`.
* `Real.log_abs_cos_sub_cos_eq`: hence, off the angles with `cos θ = cos φ`, `log |cos φ - cos θ|`
  is a sum of logarithmic distances on the unit circle, minus `log 2`.
-/

public section

namespace TauCeti

open Complex Metric Set
open scoped Real

/-- The circle of radius `R ≥ 0` about `c` has distance `R` from `c`. -/
theorem norm_circleMap_sub_center (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖circleMap c R θ - c‖ = R := by
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hR]

/-- A circle of radius `r ∈ [a, b]` about `z₀`, with `0 ≤ a`, lies in the closed annulus
`a ≤ |z - z₀| ≤ b`. -/
theorem circleMap_mem_setOf_le_norm_sub_le {z₀ : ℂ} {a b r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Icc a b)
    (θ : ℝ) : circleMap z₀ r θ ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
  rw [mem_ofPred_eq, norm_circleMap_sub_center z₀ (ha.trans hr.1)]
  exact hr

end TauCeti

namespace AnalyticOnNhd

open Metric

end AnalyticOnNhd

namespace ContinuousOn

open Metric

end ContinuousOn

namespace TauCeti

open ComplexConjugate

end TauCeti

namespace Real

open ComplexConjugate

end Real
