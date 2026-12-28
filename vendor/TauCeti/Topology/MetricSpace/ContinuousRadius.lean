/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/MetricSpace/ContinuousRadius.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.UniformSpace.Compact

import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Continuous radii for covers and diagonal neighbourhoods

A map inducing the topology from a pseudometric space admits a positive continuous radius.
For each source point `x`, the preimage of the ball around `f x` with twice the chosen
radius lies in one member of a prescribed open cover of the source. The radius can also
be bounded by a positive constant assigned to that member. No local finiteness of the
given cover or compactness of the source space is required.

This combines Mathlib's convex-valued partition-of-unity selection theorem
`exists_continuous_forall_mem_convex_of_local_const` with metric balls. In tubular
neighbourhood arguments, comparing the larger of two radii puts both base points
in a single local injectivity neighbourhood.

An open family of diagonal neighbourhoods on a compact pseudometric space also admits a
positive continuous radius over a normal paracompact parameter space, without compactness
of that parameter space. This uses Mathlib's generalized tube lemma, its compact-space
diagonal/uniformity comparison, and the same convex selection theorem. The radii control
individual steps of local transports, without averaging invertible operators.

Similarly, an open subset of `X × Y` containing the graph of a continuous map `F : X → Y` into a
pseudometric space contains `{(x, y) | dist y (F x) < δ x}` for a positive continuous function `δ`
on a normal paracompact space `X` (`IsOpen.exists_continuous_pos_forall_dist_lt`). This is the
variable radius of a relative approximation whose straight-line homotopy must stay in a prescribed
open set. For the zero map into `ℝ` it says that an open subset of `ℝ × X` containing `{0} × X`
contains a tube `{(t, x) | |t| < ε x}` of positive continuous width
(`IsOpen.exists_continuous_pos_forall_abs_lt`), the shape of a collar of variable width around a
noncompact hypersurface.

Along a continuous map `G` into a pseudometric space, an open set `U` has a continuous margin
`ε ≥ 0`, positive wherever `G z ∈ U`, such that every point within `ε z` of `G z` lies in `U`
(`IsOpen.exists_continuous_forall_dist_lt`, and `IsOpen.exists_continuousOn_forall_dist_lt` for
a map continuous on a set). It is the distance to the complement of `U`; for
the open set of invertible operators it is a margin of invertibility.

Reference: J. M. Lee, *Introduction to Smooth Manifolds*, second edition,
Theorem 6.24, the variable-radius shrinking argument.
-/

public section

open Set Filter Topology

namespace Topology.IsInducing

variable {X Y ι : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {f : X → Y}

/-- Choose positive continuous radii subordinate to an open cover of the source space.
At each point, one cover member contains every point whose image is within twice the
chosen radius, and its assigned positive bound exceeds that radius. -/
theorem exists_continuous_radius_subordinate (hf : IsInducing f)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ r : C(X, ℝ), (∀ x, 0 < r x) ∧ ∀ x, ∃ i, x ∈ U i ∧ r x < ε i ∧
      ∀ y, dist (f x) (f y) < 2 * r x → y ∈ U i := by
  let := hf.pseudoMetrizableSpace
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  -- At each point the admissible radii form an interval: shrinking preserves admissibility.
  let T : X → Set ℝ := fun x => {r | 0 < r ∧ ∃ i, x ∈ U i ∧ r < ε i ∧
    ∀ y, dist (f x) (f y) < 2 * r → y ∈ U i}
  have hT (x : X) : Convex ℝ (T x) := by
    refine OrdConnected.convex ⟨?_⟩
    rintro a ⟨ha, -⟩ b ⟨-, i, hxi, hb, hball⟩ c ⟨hac, hcb⟩
    exact ⟨ha.trans_le hac, i, hxi, hcb.trans_lt hb, fun y hy ↦ hball y (by linarith)⟩
  have hlocal (x : X) : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ T y := by
    obtain ⟨i, hxi⟩ := hcov x
    obtain ⟨O, hO, hpre⟩ := hf.isOpen_iff.mp (hU i)
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hO (f x) (by rwa [← hpre] at hxi)
    have hsub : ∀ z, dist (f z) (f x) < d → z ∈ U i := fun z hz ↦ hpre ▸ hball hz
    have hc : 0 < min (d / 3) (ε i / 2) := lt_min (by positivity) (half_pos (hε i))
    have hcd := min_le_left (d / 3) (ε i / 2)
    refine ⟨min (d / 3) (ε i / 2), ?_⟩
    filter_upwards [(hf.continuous.tendsto x).eventually (Metric.ball_mem_nhds _ hc)]
      with y (hy : dist (f y) (f x) < _)
    refine ⟨hc, i, hsub y (by linarith), (min_le_right _ _).trans_lt (half_lt_self (hε i)),
      fun z hz ↦ hsub z ?_⟩
    linarith [dist_triangle (f z) (f y) (f x), dist_comm (f z) (f y)]
  obtain ⟨r, hr⟩ := exists_continuous_forall_mem_convex_of_local_const hT hlocal
  exact ⟨r, fun x => (hr x).1, fun x => (hr x).2⟩

end Topology.IsInducing

open Metric
open scoped Uniformity

namespace IsOpen

variable {X K : Type*} [TopologicalSpace X] [PseudoMetricSpace K] [CompactSpace K]
  {W : Set (X × K × K)}

end IsOpen
