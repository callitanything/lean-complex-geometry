/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/FilledHull.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.FilledHull
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.NNNorm
import TauCeti.Analysis.Normed.Module.Ball
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Boundedness and diameter of filled hulls

The filled hull `TauCeti.filledHull K` is `K` together with the bounded connected components of
its complement. Its topological API is in `TauCeti/Topology/FilledHull.lean`. In a real seminormed
space, filling preserves boundedness and diameter: for nonempty `K`, the filled hull lies in
`closedConvexHull ℝ K`, which has the same diameter as `K`.

The containment uses the geometric Hahn–Banach separation theorem
(`geometric_hahn_banach_point_closed`). A point outside the closed convex hull lies in an open
half-space disjoint from `K`. This half-space is preconnected and unbounded, so the point's
component in `Kᶜ` is unbounded. In a seminormed space, the continuous separating functional sends
bounded sets to bounded sets, while its image of this half-space contains every real number below
the separating level.

Nonemptiness is essential for the convex-hull containment: with the zero seminorm, the filled
hull of `∅` is the whole space, whereas its convex hull is empty. The diameter results need no
nonemptiness assumption because the empty hull lies in a radius-zero ball. As usual for
`Metric.diam`, an unbounded set has diameter `0`.

These bounds apply to sets enclosed by a boundary: `IsPreconnected.subset_filledHull` places a
preconnected set disjoint from `K` inside the filled hull as soon as it meets it. Thus a
preconnected set cut off from infinity by a bounded `K` has diameter at most `diam K`, without
regularity assumptions on `K`. The related frontier bound in
`TauCeti/Analysis/Normed/Module/DiamFrontier.lean` requires the whole frontier to lie in `K`;
`TauCeti.subset_filledHull_of_frontier_subset` connects the two forms of enclosure.

## Main results

* `TauCeti.filledHull_sphere` — filling a sphere gives the closed ball.
* `TauCeti.range_smul_coe_sphere_subset_filledHull_sdiff` — scaling the unit sphere by `r`
  places its image strictly inside the sphere of radius `R` whenever `‖r‖ < R`.
* `TauCeti.filledHull_subset_closedConvexHull` — the filled hull of a nonempty set lies in its
  closed convex hull.
* `TauCeti.isBounded_filledHull` and `TauCeti.diam_filledHull` — filling preserves boundedness
  and diameter.
* `TauCeti.diam_le_diam_of_subset_filledHull` and
  `IsPreconnected.diam_le_diam_of_disjoint` — sets enclosed by a bounded `K` are no wider than `K`.
* `TauCeti.filledHull_empty` — the empty hull is empty in a nontrivial real normed space.
* `TauCeti.connectedComponentIn_compl_eq_of_unbounded_component` — the unbounded complementary
  component of a bounded set is unique in dimension at least two.
* `TauCeti.mem_filledHull_or_mem_filledHull_of_notMem_connectedComponentIn` — of two points in
  different complementary components, at least one lies in the filled hull, in dimension at
  least two.
* `TauCeti.compl_filledHull_eq_connectedComponentIn`, `TauCeti.isConnected_compl_filledHull`, and
  `TauCeti.filledHull_eq_self_iff_isConnected_compl`: outside its filled hull, the complement of a
  bounded set is a single component in dimension at least two, so a bounded set equals its filled
  hull exactly when its complement is connected.
* `TauCeti.filledHull_subset_interior_filledHull`: in dimension at least two, any subset of the
  interior of `filledHull K` (for bounded `K`) has its entire filled hull inside that interior.
* `IsCompact.filledHull_subset_ball`: if a compact set lies inside an open ball, so does its
  filled hull.
* `IsCompact.filledHull_eq_Icc_sInf_sSup` and `TauCeti.filledHull_pair`: in `ℝ`, the filled hull
  of a nonempty compact set is `[sInf K, sSup K]`, and the filled hull of `{a, b}` is `uIcc a b`.
-/

public section

namespace TauCeti

open Bornology Metric Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K S : Set E}

/-- The filled hull of a nonempty set lies in its closed convex hull. Nonemptiness is essential:
with the zero seminorm, `filledHull ∅ = univ`, while `closedConvexHull ℝ ∅ = ∅`. -/
theorem filledHull_subset_closedConvexHull (hK : K.Nonempty) :
    filledHull K ⊆ closedConvexHull ℝ K := by
  intro x hx
  rw [mem_filledHull_iff] at hx
  by_contra hxC
  obtain ⟨φ, u, hφx, hφC⟩ := geometric_hahn_banach_point_closed convex_closedConvexHull
    isClosed_closedConvexHull hxC
  -- The open half-space cut off by `φ` is a preconnected subset of `Kᶜ` containing `x`.
  have hHK : {y | φ y < u} ⊆ Kᶜ :=
    fun y hy hyK => absurd (hφC y (subset_closedConvexHull hyK)) (not_lt.mpr hy.le)
  have hsub : {y | φ y < u} ⊆ connectedComponentIn Kᶜ x :=
    (convex_halfSpace_lt φ.toLinearMap.isLinear u).isPreconnected.subset_connectedComponentIn
      hφx hHK
  -- It is unbounded, because a nonempty `K` forces `φ` to be nonzero.
  obtain ⟨b, hb⟩ := hK
  have hφne : (φ : E →ₗ[ℝ] ℝ) ≠ 0 := by
    intro h
    have hzero : ∀ y : E, φ y = 0 := fun y =>
      (LinearMap.congr_fun h y).trans (LinearMap.zero_apply y)
    have hb' := hφC b (subset_closedConvexHull hb)
    rw [hzero] at hφx hb'
    linarith
  obtain ⟨R, hR⟩ := (φ.lipschitzWith.isBounded_image (hx.subset hsub)).bddBelow
  have hφsurj : Function.Surjective φ := LinearMap.surjective_iff_ne_zero.mpr hφne
  obtain ⟨y, hy⟩ := hφsurj (min u R - 1)
  have hyu : φ y < u := by rw [hy]; linarith [min_le_left u R]
  have hRy := hR ⟨y, hyu, rfl⟩
  rw [hy] at hRy
  linarith [min_le_right u R]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

variable {x y : E}

end TauCeti
