/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Meromorphic/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Meromorphic.Basic

/-!
# Basic properties of meromorphic functions

`Mathlib.Analysis.Meromorphic.Basic` proves `Meromorphic.measurable` for functions meromorphic on
the whole field `𝕜`. Functions meromorphic only on a subset `s : Set 𝕜`—such as an open disc or an
interior circle where boundary singularities prevent a global meromorphic extension—still restrict
to Borel-measurable maps on `s`: the analytic locus in `s` is open in the subspace topology and its
complement in `s` is countable by `MeromorphicOn.countable_compl_analyticAt_inter`. This file
records domain-restricted measurability and sphere-restriction helpers for `MeromorphicOn`, and that
a function meromorphic at a point is differentiable on a punctured neighbourhood of it.

## Main results

* `MeromorphicOn.measurable_domRestrict`: if `f` is meromorphic on `s`, then `s.domRestrict f` is
  measurable (with no measurability assumption on `s`).
* `MeromorphicOn.measurable_comp`: precomposing a function meromorphic on `s` with a measurable map
  landing in `s` yields a measurable function.
* `MeromorphicOn.sphere_abs_of_closedBall`: if `f` is meromorphic on `Metric.closedBall c r` with
  `0 ≤ r`, then `f` is meromorphic on `Metric.sphere c |r|`.
* `MeromorphicAt.eventually_differentiableAt`: a function meromorphic at `x` is differentiable on a
  punctured neighbourhood of `x`.
-/

public section

open Set Topology

/-- A function meromorphic at `x` is differentiable on a punctured neighbourhood of `x`. -/
theorem MeromorphicAt.eventually_differentiableAt {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {f : 𝕜 → E} {x : 𝕜}
    (hf : MeromorphicAt f x) : ∀ᶠ z in 𝓝[≠] x, DifferentiableAt 𝕜 f z :=
  hf.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
