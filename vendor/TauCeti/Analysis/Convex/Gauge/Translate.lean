/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Convex/Gauge/Translate.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convex.Gauge
public import TauCeti.Analysis.LocallyConvex.Bounded
public import TauCeti.Topology.Algebra.Group.Neighborhood

/-!
# The gauge centred at a point

The gauge of a set `s` centred at a point `p` is the gauge of the translate
`(p + ·) ⁻¹' s = {v | p + v ∈ s}`, evaluated at `x - p`. This file transports the basic
properties of Mathlib's gauge, which is centred at `0`, to an arbitrary centre `p`, using the
translation lemmas `TauCeti.preimage_add_mem_nhds_zero` and `TauCeti.frontier_preimage_add` from
`TauCeti.Topology.Algebra.Group.Neighborhood`:

* `TauCeti.gauge_preimage_add_sub_pos_iff`: for a bounded neighbourhood of `p` the gauge centred
  at `p` is positive exactly off `p`, using `Bornology.IsVonNBounded.preimage_add` from
  `TauCeti.Analysis.LocallyConvex.Bounded`;
* `TauCeti.gauge_preimage_add_sub_eq_one_iff_mem_frontier`: for a convex neighbourhood of `p` the
  gauge centred at `p` takes the value one exactly on the frontier;
* `TauCeti.le_gauge_preimage_add_of_subset_closedBall`: if `s ⊆ closedBall p R`, the gauge
  centred at `p` is at least `‖x - p‖ / R`;
* `Convex.lipschitzWith_gauge_preimage_add`: if `ball p r ⊆ s` for a convex `s`, the gauge
  centred at `p` is `r⁻¹`-Lipschitz.
-/

public section

open Set Metric Topology Bornology
open scoped NNReal

namespace TauCeti

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {s : Set E} {p x : E}

/-- A point lies on the frontier of a convex neighbourhood `s` of `p` exactly when the gauge of `s`
centred at `p` takes the value one there. -/
theorem gauge_preimage_add_sub_eq_one_iff_mem_frontier (hs : Convex ℝ s) (hp : s ∈ 𝓝 p) :
    gauge ((p + ·) ⁻¹' s) (x - p) = 1 ↔ x ∈ frontier s := by
  rw [gauge_eq_one_iff_mem_frontier (hs.translate_preimage_right p)
    (preimage_add_mem_nhds_zero hp), frontier_preimage_add]
  simp

end TopologicalVectorSpace

end TauCeti
