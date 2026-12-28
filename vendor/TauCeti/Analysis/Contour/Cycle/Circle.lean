/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Contour/Cycle/Circle.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Contour.Cycle.Winding
public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Circles as contour cycles

The counterclockwise circle `circleMap c R` on `[0, 2π]` is a closed `C¹` curve. This file packages
it as a one-generator contour cycle and identifies its cycle invariants with the classical ones:
the cycle integral is Mathlib's circle integral `∮ z in C(c, R), f z`, the trace is the sphere of
radius `|R|`, and the winding number is `1` inside the disc and `0` outside it.

Circles are the comparison cycles for cycle integrals whose integrand is controlled near infinity,
such as Banach-algebra resolvents.

## Main definitions

* `TauCeti.Contour.circleCurve`: the circle as a closed absolutely continuous curve.
* `TauCeti.Contour.circleCycle`: the corresponding one-generator contour cycle.

## Main results

* `TauCeti.Contour.Cycle.integral_circleCycle`: its cycle integral is the circle integral.
* `TauCeti.Contour.Cycle.trace_circleCycle`: its trace is the sphere.
* `TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt`,
  `TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist`,
  `TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt_abs`,
  `TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_abs_lt_dist`: its winding numbers.
* `TauCeti.Contour.Cycle.windingNumber_sum_zsmul_circleCycle`: the winding number of an integer
  combination of circles of radius `r`, at a centre more than `r` away from the other centres.
* `TauCeti.Contour.Cycle.windingWeight_circleCycle`: its trace-zero winding weight is the
  indicator of `ball c |R|`.
* `TauCeti.Contour.Cycle.isIn_and_isNullHomologous_sub_circleCycle`,
  `TauCeti.Contour.Cycle.windingWeight_sub_circleCycle_ae_eq`: excising a small circle about a
  point off the trace gives a punctured null-homologous cycle whose winding weight is the indicator
  of `Δ \ closedBall ξ ε` a.e.
-/

public section

noncomputable section

open MeasureTheory Metric Set

open scoped Real

namespace TauCeti.Contour

/-- The counterclockwise circle `circleMap c R` on `[0, 2π]`, bundled as a closed absolutely
continuous curve. -/
def circleCurve (c : ℂ) (R : ℝ) : AbsolutelyContinuousClosedCurve :=
  AbsolutelyContinuousClosedCurve.of (circleMap c R)
    (absolutelyContinuousOnInterval_circleMap c R 0 (2 * π))
    (by simpa using (periodic_circleMap c R 0).symm)

/-- The counterclockwise circle `circleMap c R` on `[0, 2π]` as a one-generator contour cycle. -/
def circleCycle (c : ℂ) (R : ℝ) : Cycle :=
  FreeAddCommGroup.of (circleCurve c R)

namespace Cycle

/-- Integrating over the circle cycle gives Mathlib's circle integral. -/
@[simp]
theorem integral_circleCycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (c : ℂ) (R : ℝ) :
    integral f (circleCycle c R) = ∮ z in C(c, R), f z := by
  rw [circleCycle, circleCurve, integral_of_raw, circleIntegral]

/-- The trace of the circle cycle is the sphere of radius `|R|`. -/
@[simp]
theorem trace_circleCycle (c : ℂ) (R : ℝ) : trace (circleCycle c R) = sphere c |R| := by
  rw [circleCycle, circleCurve, trace_of_raw, Complex.image_circleMap_uIcc]

/-- The circle cycle winds once around every point inside its disc. -/
theorem windingNumber_circleCycle_eq_one_of_dist_lt {c w : ℂ} {R : ℝ} (hw : dist w c < R) :
    windingNumber w (circleCycle c R) = 1 := by
  rw [circleCycle, circleCurve, windingNumber_of_raw,
    Contour.windingNumber_circleMap_eq_one_of_dist_lt hw]

/-- The circle cycle does not wind around points outside its closed disc. -/
theorem windingNumber_circleCycle_eq_zero_of_lt_dist {c w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hw : R < dist w c) : windingNumber w (circleCycle c R) = 0 := by
  rw [circleCycle, circleCurve, windingNumber_of_raw,
    Contour.windingNumber_circleMap_eq_zero_of_lt_dist hR hw]

/-- The winding number of `∑_{s ∈ T} n s • C(s, r)` about a point `z ∈ T` is `n z` when the other
points of `T` are more than `r` away from `z`: only the circle about `z` winds around it. -/
theorem windingNumber_sum_zsmul_circleCycle {T : Finset ℂ} {n : ℂ → ℤ} {r : ℝ} (hr : 0 < r)
    {z : ℂ} (hz : z ∈ T) (hsep : ∀ w ∈ T, w ≠ z → r < dist z w) :
    windingNumber z (∑ s ∈ T, n s • circleCycle s r) = n z := by
  rw [map_sum, Finset.sum_eq_single z (fun s hs hsz ↦ by
      rw [map_zsmul, windingNumber_circleCycle_eq_zero_of_lt_dist hr.le (hsep s hs hsz),
        smul_zero])
      (fun h ↦ absurd hz h)]
  rw [map_zsmul, windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hr)]
  simp

end Cycle

end TauCeti.Contour
