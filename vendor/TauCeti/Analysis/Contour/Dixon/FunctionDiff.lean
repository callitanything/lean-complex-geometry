/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
-- Modified copy of TauCeti/Analysis/Contour/Dixon/FunctionDiff.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Contour.Dixon.Def
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Dixon.H1Diff
import TauCeti.Analysis.Contour.Dixon.H2.Diff
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant

/-!
# The Dixon function is entire

Dixon's glued function `dixonFunction f U γ a b` — equal to `dixonH1` on `U` and `dixonH2` off `U`
— is complex-differentiable on all of `ℂ` when `f` is holomorphic on the open set `U` and the
curve `γ` lives in `U`, is null-homologous there, and is absolutely continuous. On `U`
it agrees with the holomorphic `dixonH1`; off `U` (hence off the curve) it agrees with the
holomorphic `dixonH2`, and the two pieces match across `∂U` because the winding number vanishes
there, so the `h₁`/`h₂` identity collapses.

## Main results

* `TauCeti.Contour.differentiable_dixonFunction` — `dixonFunction f U γ a b` is entire for a
  null-homologous absolutely continuous curve. It is built from a private gluing core that takes
  the off-`U` winding-vanishing hypothesis directly, which the null-homologous case then discharges.
* `TauCeti.Contour.dixonFunction_eq_dixonH2_of_windingNumber_zero` — off the curve with winding
  number `0` and the Cauchy integrand integrable, `dixonFunction` equals `dixonH2` (the pointwise
  gluing fact used here and downstream).
* `TauCeti.Contour.cauchy_integrand_intervalIntegrable` — the `dixonH2` integrand
  `f (γ ·) / (γ · - w) · deriv γ` is interval-integrable for `w` off the curve (discharges the
  integrand hypothesis above, needing only `f` continuous on `U`).

This is the analyticity input to the Liouville step of Dixon's proof of the homology form of
Cauchy's theorem, recorded as `TauCeti.Contour.homologyCauchyTheorem`.

## Provenance

Adapted from `dixonFunction_differentiable` in `DixonDiff.lean` of the AINTLIB `LeanModularForms`
development, restated for a raw `γ : ℝ → ℂ` on an oriented interval. See J. D. Dixon, *A brief proof
of Cauchy's integral theorem* (1971).
-/

public section

open Complex MeasureTheory Set

open scoped Real Interval Topology

namespace TauCeti.Contour

section

variable {f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ}

/-- **The Cauchy-type integrand is interval-integrable.** `f (γ ·) / (γ · - w) · deriv γ` is
interval-integrable for `w` off the curve: a continuous factor (using `f` continuous on `U ⊇ γ`,
`γ` continuous, and `γ` avoiding `w`) times the interval-integrable derivative. This is the
integrand of `dixonH2 f γ a b w`, and supplies the `h_cauchy_int` hypothesis of
`dixonH1_eq_dixonH2_sub_windingNumber_mul_f` and of
`dixonFunction_eq_dixonH2_of_windingNumber_zero`; in Dixon's application `f` is holomorphic on `U`,
but only continuity is used here. -/
theorem cauchy_integrand_intervalIntegrable (hf : ContinuousOn f U)
    (hγ_cont : ContinuousOn γ (uIcc a b)) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b)
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ w) :
    IntervalIntegrable (fun t ↦ f (γ t) / (γ t - w) * deriv γ t) volume a b :=
  hderiv_int.continuousOn_mul (((hf.comp hγ_cont hγU).div
    (hγ_cont.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr (hoff t ht)))

end

end TauCeti.Contour
