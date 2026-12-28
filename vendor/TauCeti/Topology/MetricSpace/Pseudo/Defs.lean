/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/MetricSpace/Pseudo/Defs.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spheres and balls in pseudo-metric spaces

A sphere of positive radius `r < R` lies in the open ball of radius `R` about the same centre
(`Metric.sphere_abs_subset_ball`); the radius is written `|r|`, as in circle integrals.

For `R > 0` and a ratio `c > 1`, the annuli `R c ^ k ≤ dist y x < R c ^ (k + 1)`, `k ∈ ℤ`, cover
the points at positive distance from `x` (`Metric.iUnion_ball_diff_ball_mul_zpow`). With `c = 2`
this is the dyadic decomposition used to split singular integrals into shells.

Along `l ×ˢ 𝓝 x`, a radius sequence tending to zero plus the distance to `x` eventually
stays below any positive `r` (`Metric.eventually_add_dist_lt_of_tendsto_zero`), so the closed
balls of those radii about the points near `x` eventually lie in `ball x r`.

The bounded transform `dist x y / (1 + dist x y)` satisfies the triangle inequality
(`Metric.dist_div_one_add_dist_le`).

On the real line, the extended distance from `b` to `a ≤ b` is `b - a`
(`Real.edist_eq_ofReal_sub_of_le`).

In a Hausdorff pseudometric space, if `f → a` and `g → b` along a nontrivial filter `l` with
`dist (g z) (f z) ≤ dist (f z) a` eventually, then `a = b`
(`Filter.Tendsto.eq_of_eventually_dist_le`).

The metric entourages `{p | dist p.1 p.2 < ε}` and `{p | dist p.1 p.2 ≤ ε}` grow with `ε`
(`Metric.monotone_ofPred_dist_lt`, `Metric.monotone_ofPred_dist_le`).
-/

public section

open Metric

open Filter Topology in
/-- If `f` tends to `a` and `g` tends to `b` along a nontrivial filter `l` in a Hausdorff
pseudometric space, and eventually `dist (g z) (f z) ≤ dist (f z) a`, then `a = b`. -/
theorem Filter.Tendsto.eq_of_eventually_dist_le {α β : Type*} [PseudoMetricSpace β] [T2Space β]
    {l : Filter α} [l.NeBot] {f g : α → β} {a b : β} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) (h : ∀ᶠ z in l, dist (g z) (f z) ≤ dist (f z) a) : a = b :=
  tendsto_nhds_unique
    (hf.congr_dist (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
      (h.mono fun z hz ↦ dist_comm (g z) (f z) ▸ hz) (tendsto_iff_dist_tendsto_zero.1 hf)))
    hg
