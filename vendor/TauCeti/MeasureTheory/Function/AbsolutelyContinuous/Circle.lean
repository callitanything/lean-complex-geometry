/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/AbsolutelyContinuous/Circle.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Absolute continuity of `circleMap`

The complex circle parametrization `circleMap c R` is Lipschitz (`lipschitzWith_circleMap`), hence
absolutely continuous on every parameter interval.

Conversely, an angle function `θ` whose values stay in an open arc of length `2π` is absolutely
continuous as soon as the curve `circleMap c R ∘ θ` is, for `R ≠ 0`: on such an arc the angle is
recovered from the point of the circle by a branch of the logarithm.
-/

public section

open Complex Set
open scoped Real

namespace TauCeti

/-- The circle parametrization `circleMap c R` is absolutely continuous on every real parameter
interval, for arbitrary center `c` and signed radius `R`. -/
theorem absolutelyContinuousOnInterval_circleMap (c : ℂ) (R a b : ℝ) :
    AbsolutelyContinuousOnInterval (circleMap c R) a b :=
  (lipschitzWith_circleMap c R).lipschitzOnWith.absolutelyContinuousOnInterval

end TauCeti
