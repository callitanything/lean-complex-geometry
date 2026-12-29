/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/MetricSpace/Thickening.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Sets.Compacts

import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Ring.Periodic

/-!
# Thickenings

Compact pairwise disjoint sets in a finite family in an extended metric space have pairwise
disjoint thickenings of one common positive radius. This supplies uniformly separated
neighborhoods, all of the same metric size. A locally finite family of pairwise disjoint compact
sets still admits pairwise disjoint closed thickenings, with radii depending on the member
(`LocallyFinite.exists_cthickenings_pairwiseDisjoint`). In a proper space, closed thickenings of
the members of a locally finite family by bounded radii again form a locally finite family
(`LocallyFinite.cthickening`).

For a finite extended radius `δ`, the open `δ.toReal`-thickening of a set consists of the points
at extended distance less than `δ` from some point of the set
(`TauCeti.thickening_toReal_eq_setOf_exists_edist_lt`). In a pseudometric space, the closed
`δ`-thickening of a nonempty set, for `δ ≥ 0`, consists of the points at distance at most `δ`
from it (`TauCeti.mem_cthickening_iff_infDist_le`). This is the closed counterpart of Mathlib's
`Metric.mem_thickening_iff_infDist_lt`, and describes closed
thickenings as sublevel sets of the distance function, and their complements as strict
superlevel sets (`TauCeti.compl_cthickening_eq_setOf_lt_infDist`). If the Hausdorff extended
distance between `s` and `t` is at most `η ≥ 0`, the closed `r`-thickening of `s` lies in the closed
`(r + η)`-thickening of `t` for every `r ≥ 0`
(`TauCeti.cthickening_subset_cthickening_add_of_hausdorffEDist_le`). If a compact set does not meet
the closed `δ`-thickening of a set `t`, its own closed `δ`-thickening does not meet `t`
(`IsCompact.disjoint_cthickening_left`). A point is not in the closed `δ`-thickening of the
complement of a ball around it of larger radius (`TauCeti.notMem_cthickening_compl_ball`). A ball
`B(y, r)` meeting a set has the concentric ball `B(y, ρ)` in its `δ`-thickening when `ρ + r ≤ δ`
(`TauCeti.ball_subset_thickening_of_inter_nonempty`). If `g = 1` on the topological support of
`f` and `h = 1` on the closed `R`-thickening of the topological support of `g`, then `h = 1` on
the topological support of `f` (`TauCeti.forall_mem_tsupport_eq_one_of_cthickening`). In a proper
space, the closed `δ`-thickening of a compact set is compact
(`TopologicalSpace.Compacts.cthickening`). If balls of radius `η` cover a set `T`, the closed
balls of radius `η` meeting `T` among them lie in the closed `2 η`-thickening of `T`, so their
union contains `T` and has extended diameter at most `ediam T + 4 η`
(`TauCeti.exists_subset_biUnion_closedBall_and_ediam_le`).

A closed set in a pseudometric space is the intersection of an antitone sequence of open sets
inside any set whose interior contains it, namely the intersections of that interior with
thickenings of radii `1 / (n + 1)` (`IsClosed.exists_antitone_isOpen_iInter_eq`). In a locally
compact, locally connected pseudometrizable space, a compact set has an antitone basis of open
neighbourhoods, each with compact closure inside the previous one and with every connected
component meeting the set (`IsCompact.exists_hasAntitoneBasis_nhdsSet`). Holomorphic germs along
a compact subset of `ℂⁿ` are the inductive limit of the bounded holomorphic functions on such a
basis, whose restriction maps are then compact and injective.
If the `δ`-thickenings of two sets are disjoint, every point of the first is at distance at least
`δ / 2` from the closed `δ / 2`-thickening of the second
(`Disjoint.half_le_dist_of_mem_cthickening`).

On the real line, the terms of an injective two-sided sequence tending to `-∞` and `+∞` at its two
ends have pairwise disjoint closed intervals around them forming a locally finite family
(`TauCeti.exists_closedBall_pairwiseDisjoint_locallyFinite`). An open subset of `X × ℝ` containing
a vertical line contains a tube around it, whose radius is locally bounded below by positive
constants (`IsOpen.exists_tube_subset`). An open subset of `ℝ × X` invariant under the integer
translations of the first coordinate and containing `ℝ × K`, for a compact `K`, contains a band
`ℝ × thickening δ K` (`IsCompact.exists_univ_prod_thickening_subset_open`). So a continuous
function on `ℝ × X`, `1`-periodic in the first coordinate and positive on `ℝ × K`, is bounded below
by a positive constant on such a band (`IsCompact.exists_pos_forall_le_of_periodic`). The
`δ`-thickening of a nonempty closed interval `[a, b]` is the open interval `(a - δ, b + δ)`
(`Real.thickening_Icc`).

For an open set `s` with nonempty complement and `δ → 0`, the sets `{y | δ < infDist y sᶜ}`
exhaust `s` from the inside, eventually containing a ball around each point of `s`
(`IsOpen.exists_eventually_closedBall_subset_setOf_lt_infDist`). If `s` is moreover bounded in a
proper space, a function continuous on `closure s` and at most `m` on `frontier s` is below
`m + η` near the complement of `s` (`IsOpen.exists_pos_forall_lt_add_of_infDist_lt`).
A compact subset `K` of an open set `U` has a radius `δ > 0` such that the closed `δ`-balls
around the points of `cthickening δ K` stay in `U`
(`IsCompact.exists_forall_closedBall_subset_of_isOpen`).
In a proper space, a compact subset of an open set `Ω` has an open neighbourhood with compact
closure inside `Ω` containing all closed balls of small enough radius about its points
(`IsCompact.exists_isOpen_closedBall_subset`).
Under a `K`-Lipschitz map, the `R / K`-thickening of a preimage lies in the preimage of the
`R`-thickening (`LipschitzWith.thickening_preimage_subset_preimage_thickening`), and likewise for
closed thickenings (`LipschitzWith.cthickening_preimage_subset_preimage_cthickening`). A map that
is `K`-Lipschitz with `K ≤ 1` sends the `δ`-thickening of a set into the `δ`-thickening of its image
(`LipschitzWith.image_thickening_subset`).
-/

public section

open Set Metric Function
open scoped Topology NNReal ENNReal

namespace TauCeti

/-- The closed `δ`-thickening of a compact set in a proper pseudometric space, as a compact set. -/
def _root_.TopologicalSpace.Compacts.cthickening {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (δ : ℝ) (K : TopologicalSpace.Compacts X) : TopologicalSpace.Compacts X :=
  ⟨Metric.cthickening δ K, K.isCompact.cthickening⟩

@[simp]
theorem _root_.TopologicalSpace.Compacts.coe_cthickening {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] (δ : ℝ) (K : TopologicalSpace.Compacts X) :
    (K.cthickening δ : Set X) = Metric.cthickening δ K :=
  (rfl)

end TauCeti

/-- If the `δ`-thickenings of `A` and `s` are disjoint, every point of `A` is at distance at least
`δ / 2` from the closed `δ / 2`-thickening of `s`. -/
theorem Disjoint.half_le_dist_of_mem_cthickening {X : Type*} [PseudoMetricSpace X]
    {A s : Set X} {δ : ℝ} (h : Disjoint (thickening δ A) (thickening δ s)) (hδ : 0 < δ)
    {x y : X} (hx : x ∈ A) (hy : y ∈ cthickening (δ / 2) s) : δ / 2 ≤ dist x y := by
  by_contra! hxy
  exact disjoint_left.1 h
    (mem_thickening_iff.2 ⟨x, hx, ((dist_comm _ _).trans_lt hxy).trans (half_lt_self hδ)⟩)
    (cthickening_subset_thickening' hδ (half_lt_self hδ) s hy)

namespace LocallyFinite

variable {ι X : Type*}

end LocallyFinite

section

open Filter

namespace TauCeti

end TauCeti

end
