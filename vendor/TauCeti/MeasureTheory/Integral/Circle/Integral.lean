/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Integral/Circle/Integral.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Circle integrals: linear maps, the angle interval and the radius

This file records that continuous linear maps commute with Mathlib's circle integrals
`∮ z in C(c, R), f z`, the circle-integral analogue of
`ContinuousLinearMap.intervalIntegral_comp_comm`. It also writes a circle integral over the angle
interval `[-π, π]` instead of `[0, 2π]`, and shows that for `f` continuous on a closed disc the
circle integrals over the concentric circles depend continuously on the radius up to the
boundary circle. By periodicity of `circleMap` a circle integral may also be computed over
any parameter interval `[a, a + 2π]`.

## Main results

* `ContinuousLinearMap.circleIntegral_comp_comm`: continuous linear maps commute with circle
  integrals.
* `circleIntegral.integral_zero`: the circle integral of the zero function is `0`.
* `circleIntegral.integral_of_not_completeSpace`: in an incomplete codomain every circle integral
  is `0`.
* `TauCeti.circleIntegral_eq_intervalIntegral_add_two_pi`: a circle integral may be computed over
  any parameter interval of length `2π`.
* `TauCeti.integral_neg_pi_pi_eq_circleIntegral`: a circle integral as an integral over
  `[-π, π]`.
* `TauCeti.intervalIntegral_circleMap_sub_mul`: the integral over `t ∈ [0, 1]` around a circle run
  through clockwise at the speed `2π` is the integral over the angles `[-π, π]` divided by `2π`.
* `ContinuousOn.continuousOn_circleIntegral`: for `f` continuous on the closed disc
  `|z - c| ≤ R`, the map `r ↦ ∮ z in C(c, r), f z` is continuous on `[-R, R]`.
* `TauCeti.norm_circleIntegral_sub_inv_smul_sub_le` and
  `TauCeti.norm_circleIntegral_sub_inv_smul_sub_le_sSup`: quantitative bounds on
  `‖(∮ z in C(c, R), (z - c)⁻¹ • f z) - (2 * π * I) • y‖` in terms of `‖f z - y‖` on the circle.
* `Filter.Tendsto.tendsto_circleIntegral_sub_inv_smul_nhdsNE`,
  `ContinuousAt.tendsto_circleIntegral_sub_inv_smul_nhdsNE`, and
  `ContinuousOn.tendsto_circleIntegral_sub_inv_smul_nhdsNE`: for maps into a complete space, as
  `R → 0` with `R ≠ 0`, `∮ z in C(c, R), (z - c)⁻¹ • f z` tends to `(2 * π * I) • y` from a
  punctured limit `f z → y` along `𝓝[≠] c` (or continuity at `c`) together with eventual
  circle-integrability on small positive circles (automatic for `ContinuousOn` on a neighborhood
  of `c`).
-/

public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Continuous linear maps commute with circle integrals. -/
theorem ContinuousLinearMap.circleIntegral_comp_comm [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    ∮ z in C(c, R), L (f z) = L (∮ z in C(c, R), f z) := by
  rw [circleIntegral, circleIntegral, ← L.intervalIntegral_comp_comm hf.out]
  simp only [map_smul]

/-- In an incomplete codomain every circle integral is `0`. -/
theorem circleIntegral.integral_of_not_completeSpace (hE : ¬CompleteSpace E) (f : ℂ → E) (c : ℂ)
    (R : ℝ) : ∮ z in C(c, R), f z = 0 := by
  rw [circleIntegral, intervalIntegral.integral_of_not_completeSpace hE]

open Complex Filter Metric Set
open scoped Real Topology

/-- By periodicity of `circleMap`, a circle integral may be computed over any parameter interval
`[a, a + 2π]` instead of `[0, 2π]`. -/
theorem TauCeti.circleIntegral_eq_intervalIntegral_add_two_pi (f : ℂ → E) (c : ℂ) (R a : ℝ) :
    (∮ z in C(c, R), f z) = ∫ θ in a..a + 2 * π, deriv (circleMap c R) θ • f (circleMap c R θ) := by
  have hper : Function.Periodic
      (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ)) (2 * π) := fun θ ↦ by
    simp only [deriv_circleMap, periodic_circleMap 0 R θ, periodic_circleMap c R θ]
  simpa [circleIntegral] using hper.intervalIntegral_add_eq 0 a

/-- A circle integral written over the angle interval `[-π, π]`. -/
theorem TauCeti.integral_neg_pi_pi_eq_circleIntegral (f : ℂ → E) (c : ℂ) (R : ℝ) :
    (∫ θ in -π..π, (circleMap 0 R θ * I) • f (circleMap c R θ)) = ∮ z in C(c, R), f z := by
  rw [TauCeti.circleIntegral_eq_intervalIntegral_add_two_pi f c R (-π),
    show -π + 2 * π = π by ring]
  simp only [deriv_circleMap]
