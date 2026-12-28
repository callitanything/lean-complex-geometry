/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/MetricSpace/HausdorffDistance.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Distances to sets

For a nonempty set in a pseudometric space, the extended distance `Metric.infEDist x S` equals
`ENNReal.ofReal t` for some `t ≥ 0` exactly when the real distance `Metric.infDist x S` equals `t`
(`Metric.infEDist_eq_ofReal_iff`). For any two sets `S` and `T` in a pseudometric space, the real
infimum `sInf ((fun z ↦ infDist z T) '' S)` agrees with `(⨅ z ∈ S, ⨅ ζ ∈ T, edist z ζ).toReal`
(`Metric.sInf_image_infDist_eq_toReal_biInf`), including when `S` or `T` is empty.
In a seminormed group, `Metric.infDist x s` is the infimum of the norms `‖x - y‖` over `y ∈ s`
(`Metric.infDist_eq_iInf_norm_sub`); for a set containing `0`, such as a pointed cone, it is at
most the norm, `infDist x s ≤ ‖x‖` (`Metric.infDist_le_norm_of_zero_mem`). A bound
`r ≤ C * dist x y` at every point `y` of a nonempty set passes to `r ≤ C * infDist x s`
(`Metric.le_mul_infDist`, and `Metric.le_mul_infDist_add_mul_infDist` for a bound involving two
sets); this is how quasi-optimality estimates against every element of a
subspace become estimates against the distance to it. On a bounded set the distance to the
complement is bounded (`Bornology.IsBounded.exists_forall_infDist_compl_le`), and at a point of an
open set with nonempty complement it is positive (`IsOpen.infDist_compl_pos`).
The distance from the center to a nonempty sphere is its radius
(`Metric.infDist_center_sphere`).

Hausdorff convergence to zero passes along chains of sets: if `A i` approaches `B i` and `B i`
approaches `Z` in the Hausdorff extended distance, then `A i` approaches `Z`
(`Metric.tendsto_hausdorffEDist_of_tendsto_of_tendsto`). If sets `A i` approach a closed set `Z`,
every limit of points `y i ∈ A i` lies in `Z` (`Metric.mem_of_tendsto_hausdorffEDist`). If they
approach a compact set `Z`, points `y i ∈ A i` have a cluster point in `Z`
(`Metric.exists_mem_mapClusterPt_of_tendsto_hausdorffEDist`), so a closed condition holding at the
points `y i` holds at some point of `Z`. If the `A i` eventually lie in a closed set `F`, then so
does `Z` (`Metric.subset_of_tendsto_hausdorffEDist`).
The Hausdorff extended distance between `range T` and `range S` is
`max (⨆ x, ⨅ y, edist (T x) (S y)) (⨆ y, ⨅ x, edist (T x) (S y))`
(`Metric.hausdorffEDist_range_eq_max`).

The distance functions to two sets with finite Hausdorff extended distance differ pointwise by at
most their Hausdorff distance (`Metric.abs_infDist_sub_infDist_le_hausdorffDist`). For nonempty
sets `A` and `B`, `⨆ x, |infDist x A - infDist x B| = hausdorffDist A B`
(`Metric.iSup_abs_infDist_sub_eq_hausdorffDist`). When `hausdorffEDist A B` is finite, the bound
is therefore sharp and the Hausdorff distance is the uniform distance between the distance
functions. When it is infinite, the difference is unbounded and both sides are `0`, by the
conventions for `hausdorffDist` and for the real supremum of an unbounded family.

A `K`-Lipschitz map with `K ≠ 0` multiplies the extended distance from a point to a set, and the
Hausdorff extended distance between two sets, by at most `K`
(`LipschitzWith.infEDist_image_le`, `LipschitzWith.hausdorffEDist_image_le`). This is what makes
the union-of-images operator of an iterated function system a contraction. For nonempty sets the
bound on the Hausdorff extended distance holds for every `K`, also `K = 0`
(`LipschitzWith.hausdorffEDist_image_le_of_nonempty`). Between pseudometric
spaces, a `K`-Lipschitz map sending a nonempty set `s` into `t` satisfies
`infDist (f x) t ≤ K * infDist x s` (`LipschitzWith.infDist_le_mul_infDist_of_mapsTo`).

A continuous map from a nonempty compact space into a pseudometric space has a nearest point to
every point: some value of the map minimises the distance to it
(`Continuous.exists_isMinOn_dist`).

Membership in an open set at the zeros of a map `d` is uniform on a compact set: if `A x` lies in
an open set `O` wherever `d x = 0` on a compact `K`, with `d` and `A` continuous on `K`, then every
point close to `A x` at a point `x ∈ K` where `d x` is small lies in `O`
(`IsCompact.exists_pos_forall_mem_of_norm_le`). The proof bounds `‖d x‖ + infDist (A x) Oᶜ` below
on `K`.

On a compact set disjoint from a closed set `s`, the inverse extended distance
`(infEDist x s)⁻¹` is bounded (`IsCompact.exists_forall_inv_infEDist_le`).

For an isometry `ι : Z → E` and a dense set `D ⊆ Z`, every point `y : E` has a point `z ∈ D`
whose distance to each `s : Z` is at most `2 * dist (ι s) y` plus any prescribed positive slack
(`Isometry.exists_mem_dist_le_two_mul_dist_add`). This brings an approximation made in the ambient
space `E` back to `D`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Metric

variable {X ι : Type*} [PseudoEMetricSpace X] {l : Filter ι}

end Metric

namespace LipschitzWith

open Metric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {K : ℝ≥0} {f : X → Y}

end LipschitzWith

namespace LipschitzWith

open Metric

end LipschitzWith

open Metric in
/-- **Membership in an open set near the zeros of a map is uniform on a compact set.**

Let `d` and `A` be continuous on a compact set `K`, where `A` takes values in a pseudometric space,
and let `A x` lie in an open set `O` at every zero `x ∈ K` of `d`. Then there is `δ > 0` such that,
at every point `x ∈ K` with `‖d x‖ ≤ δ`, every point within `δ` of `A x` lies in `O`. -/
theorem IsCompact.exists_pos_forall_mem_of_norm_le {X F Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {d : X → F}
    {A : X → Y} (hd : ContinuousOn d K) (hA : ContinuousOn A K) {O : Set Y} (hO : IsOpen O)
    (h : ∀ x ∈ K, d x = 0 → A x ∈ O) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, ‖d x‖ ≤ δ → dist y (A x) ≤ δ → y ∈ O := by
  -- The complement `S` of `O` is closed; if it is empty there is nothing to prove.
  set S : Set Y := Oᶜ
  have hS : IsClosed S := hO.isClosed_compl
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · exact ⟨1, one_pos, fun x _ y _ _ ↦ by simp [compl_empty_iff.1 hSe]⟩
  -- `φ x` is positive on `K`: at a zero of `d` the point `A x` lies outside `S`.
  set φ : X → ℝ := fun x ↦ ‖d x‖ + infDist (A x) S
  have hφ : ContinuousOn φ K := hd.norm.add ((continuous_infDist_pt S).comp_continuousOn hA)
  have hpos (x : X) (hx : x ∈ K) : 0 < φ x := by
    by_cases h₀ : d x = 0
    · have hx' := (hS.notMem_iff_infDist_pos hSne).1 fun hxS ↦ hxS (h x hx h₀)
      simpa [φ, h₀] using hx'
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.2 h₀) infDist_nonneg
  -- By compactness, `φ` has a positive lower bound `m` on `K`.
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' hφ hpos
  -- If `‖d x‖ ≤ m / 3`, then `A x` is at distance at least `2m / 3` from `S`, so a point of `S`
  -- cannot lie within `m / 3` of it.
  refine ⟨m / 3, by positivity, fun x hx y hdx hy ↦ ?_⟩
  by_contra hyS
  have hinf : infDist (A x) S ≤ dist y (A x) :=
    (infDist_le_dist_of_mem (hyS : y ∈ S)).trans_eq (dist_comm _ _)
  linarith [hmK x hx]
