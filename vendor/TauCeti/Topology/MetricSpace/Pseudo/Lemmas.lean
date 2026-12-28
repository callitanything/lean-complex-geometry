/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/MetricSpace/Pseudo/Lemmas.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Algebra.Support

/-!
# Balls, annuli, and convergence in pseudo-metric spaces

Open balls in locally compact pseudometric spaces are locally compact. Every neighbourhood of a
point contains a closed ball about it of arbitrarily small positive radius
(`TauCeti.exists_pos_lt_closedBall_subset`); for a map continuous at a point, some such ball is
mapped into a given neighbourhood of the image and meets the preimage of a given finite set only
in points with the same image (`TauCeti.exists_pos_image_closedBall_subset`). Every punctured
neighbourhood contains the spheres about it of all small enough positive radii
(`TauCeti.eventually_sphere_subset`).

The frontier of the closed annulus `closedBall y R \ ball y r` lies on its two boundary spheres
(`TauCeti.frontier_closedBall_sdiff_ball_subset`), and so does that of the open annulus
`ball y R ∩ (closedBall y r)ᶜ` (`TauCeti.frontier_ball_inter_compl_closedBall_subset`). A point
outside a closed ball containing the support of a function lies outside its closed support
(`TauCeti.notMem_tsupport_of_support_subset_closedBall`).

Of pairwise disjoint balls, a point of one of them lying in the union of their shrunk concentric
balls lies in its own shrunk ball (`Metric.mem_ball_mul_of_mem_iUnion`).

If `dist (x i) u ^ n ≤ g i` eventually along a filter `l` with `g → 0`, then `x → u` along `l`
(`TauCeti.tendsto_of_dist_pow_le_of_tendsto_zero`).
-/

public section

namespace TauCeti

open Filter Metric Set Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- Every punctured neighbourhood of `x` contains the sphere of radius `r` about `x` for every small
enough `r > 0`. -/
theorem eventually_sphere_subset {U : Set X} {x : X} (hU : U ∈ 𝓝[≠] x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), sphere x r ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr y hy
  refine hεU ⟨(mem_sphere.1 hy).trans_lt hr.2, fun h ↦ hr.1.ne' ?_⟩
  rw [← mem_sphere.1 hy, mem_singleton_iff.1 h, dist_self]

end TauCeti
