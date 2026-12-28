/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/MetricSpace/SeparatedBalls.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

/-!
# Small closed balls around finitely many points are separated

Around finitely many points of a metric space, closed balls of a small enough common radius lie in
prescribed neighbourhoods of their centres and are pairwise far apart: the radius is less than
half the distance between any two distinct centres, so the balls are disjoint and no point of one
ball lies on the boundary sphere of another. This is the geometric input for splitting a sum over
points near the centres as a sum over the balls, as in the contour-integral computation of sums
over the roots of a polynomial.

In a proper pseudometric space, a finite family of pairwise disjoint closed balls of radius `r`
lying in prescribed open sets can likewise be enlarged to a strictly larger common radius `r' > r`
preserving both containment and pairwise disjointness.

## Main declarations

* `TauCeti.eventually_closedBall_subset_and_lt_dist`: every small enough common radius works for
  every centre at once.
* `TauCeti.exists_pos_closedBall_subset_and_lt_dist`: a positive common radius that is small
  enough for every centre at once.
* `TauCeti.exists_pos_pairwise_le_dist`: finitely many distinct points are at mutual distances
  at least some `δ > 0`.
* `TauCeti.eq_of_dist_lt_of_dist_lt`: two such centres within the radius of a common point
  coincide.
* `TauCeti.eq_of_mem_closedBall_of_lt_dist`: a centre within the radius of another coincides
  with it.
* `TauCeti.exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff`: small punctured balls
  about a point of an open set lie in it and avoid a given finite set.
* `TauCeti.mem_and_apply_eq_of_surjOn_of_dist_lt`: a map moving the points of a separated set
  by less than the radius and onto a target is determined by the points of the target near the
  source points.
* `IsOpen.exists_gt_closedBall_subset`: in a proper pseudometric space, a closed ball contained in
  an open set remains inside it for a strictly larger radius.
* `Disjoint.exists_gt_closedBall`: in a proper pseudometric space, two disjoint closed balls of
  equal radius remain disjoint for a strictly larger radius.
* `TauCeti.exists_gt_closedBall_subset_and_pairwiseDisjoint`: in a proper pseudometric space, a
  finite pairwise-disjoint family of closed balls of common radius inside open sets admits a
  strictly larger common radius with the same properties.
* `TauCeti.sphere_subset_sdiff_of_closedBall_subset` and
  `TauCeti.continuousOn_sphere_of_closedBall_subset`: a sphere inside a family of pairwise disjoint
  closed balls contained in `U` avoids the centres and inherits continuity from `U \ T`.

For a family `θ : ι → Y` of points of a pseudometric space whose open balls of radius `s` are
pairwise disjoint (for example when `2 s ≤ dist (θ i) (θ j)` for `i ≠ j`), a point of `Y` has a
well-defined ball index: `TauCeti.ballIndex θ s i₀ y` is the index of the ball containing `y`, and
the default `i₀` when `y` lies in no ball.

* `TauCeti.pairwise_disjoint_ball_of_two_mul_le_dist`: for `2 s`-separated points the balls are
  pairwise disjoint.
* `TauCeti.mem_ball_ballIndex`: with no separation hypothesis, a point lying in some ball lies in
  the ball of its index.
* `TauCeti.ballIndex_eq_iff`: `ballIndex θ s i₀ y = i` exactly when `y` lies in the ball around
  `θ i`, or `i = i₀` and `y` lies in no ball.
* `TauCeti.le_dist_of_ballIndex_ne`: a point whose ball index is not `i` is at distance at least
  `s` from `θ i`.
* `TauCeti.ballIndex_preimage`: the preimage of a set of indices.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {X : Type*} [MetricSpace X]

/-- Around finitely many points, closed balls of every small enough common radius lie in
prescribed neighbourhoods of their centres and are pairwise far apart: twice the radius is less
than the distance between any two distinct centres. -/
theorem eventually_closedBall_subset_and_lt_dist {T : Set X} (hT : T.Finite) {U : X → Set X}
    (hU : ∀ w ∈ T, U w ∈ 𝓝 w) :
    ∀ᶠ r in 𝓝 (0 : ℝ), (∀ w ∈ T, closedBall w r ⊆ U w) ∧
      ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → 2 * r < dist w w' := by
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ T, closedBall w r ⊆ U w :=
    (eventually_all_finite hT).2 fun w hw => eventually_closedBall_subset (hU w hw)
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → 2 * r < dist w w' :=
    (eventually_all_finite hT).2 fun w _ => (eventually_all_finite hT).2 fun w' _ =>
      eventually_imp_distrib_left.2 fun hww =>
        (eventually_lt_nhds (half_pos (dist_pos.2 hww))).mono fun _ _ => by linarith
  exact h1.and h2

/-- Around finitely many points, closed balls of a small enough common radius lie in prescribed
neighbourhoods of their centres and are pairwise far apart: twice the radius is less than the
distance between any two distinct centres. -/
theorem exists_pos_closedBall_subset_and_lt_dist {T : Finset X} {U : X → Set X}
    (hU : ∀ w ∈ T, U w ∈ 𝓝 w) :
    ∃ r > 0, (∀ w ∈ T, closedBall w r ⊆ U w) ∧ ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → 2 * r < dist w w' :=
  (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (eventually_closedBall_subset_and_lt_dist T.finite_toSet hU))).exists
    (f := 𝓝[>] 0)

/-- A point within `r` of `z` is `z` itself if it is either equal to `z` or more than `2 * r` away
from it. -/
theorem eq_of_mem_closedBall_of_lt_dist {Y : Type*} [PseudoMetricSpace Y] {w z : Y} {r : ℝ}
    (hsep : w ≠ z → 2 * r < dist w z) (h : w ∈ closedBall z r) : w = z := by
  by_contra hne
  linarith [hsep hne, mem_closedBall.1 h, dist_nonneg (x := w) (y := z)]

section BallIndex

open Function

variable {ι Y : Type*} [PseudoMetricSpace Y]

end BallIndex

section ProperSpace

variable {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y]

end ProperSpace

end TauCeti

end
