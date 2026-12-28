/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Contour/Curve/Circle/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Basic facts about circular parametrizations

The derivative of `circleMap c R` is continuous (`Complex.continuous_deriv_circleMap`).

The trace of a circular parametrization over `[0,2π]` is the sphere, for arbitrary signed radii.
Consequently the exponential `t ↦ exp (2π i t / L)` and its conjugate cover the unit circle over
`[0, L]` (`Complex.image_exp_two_pi_I_div_Icc`, `Complex.image_exp_neg_two_pi_I_div_Icc`).

Substituting `w = 1/z` in a circle integral reverses the orientation of the circle:
`∮_{|w| = r} -g(1/w)/w² dw = -∮_{|z| = 1/r} g(z) dz`
(`TauCeti.Contour.circleIntegral_neg_inv_sq_smul_comp_inv`).
-/

public section

open Set Metric
open scoped Real

namespace Complex

/-- The derivative of the circle parametrisation `circleMap c R` is continuous. -/
theorem continuous_deriv_circleMap (c : ℂ) (R : ℝ) : Continuous (deriv (circleMap c R)) := by
  rw [funext (deriv_circleMap c R)]
  fun_prop

/-- The full circular trace over `[0,2π]` is exactly the circle. -/
theorem image_circleMap_uIcc (c : ℂ) (R : ℝ) :
    circleMap c R '' uIcc 0 (2 * Real.pi) = sphere c |R| := by
  rw [uIcc_of_le Real.two_pi_pos.le]
  simpa only [zero_add, range_circleMap] using
    (periodic_circleMap c R).image_Icc (a := 0) Real.two_pi_pos

end Complex

namespace TauCeti.Contour

open Complex Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

end TauCeti.Contour
