/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Compactness/LocallyCompact.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Topology.Constructions.SumProd
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# Local compactness from local data, and lifting compact sets along open maps

A space in which every point has a locally compact neighbourhood is locally compact
(`TauCeti.locallyCompactSpace_of_forall_exists_mem_nhds`).

In a locally compact subspace `S`, every neighbourhood within `S` of a compact set contains a
compact one (`TauCeti.exists_mem_nhdsSetWithin_isCompact_subset`), and the tube lemma
`generalized_tube_lemma'` holds with compact neighbourhoods
(`TauCeti.exists_mem_nhdsSetWithin_isCompact_prod_subset`).

In a locally compact, second-countable space there is a countable family of compact sets such that
every compact set `C` and every open set `W ⊇ C` have a member `K` of the family with
`C ⊆ K ⊆ W` (`TauCeti.exists_countable_compact_between`; compare Mathlib's single-set
`exists_compact_between`, which also gives `C ⊆ interior K`). This is what makes hyperspace
topologies defined through compact sets, such as the Fell topology on the closed sets, second
countable. No separation axiom is needed.

On an open subset of a locally compact space, functions eventually bounded above on every compact
subset are eventually bounded above near each point
(`TauCeti.forall_exists_mem_nhds_eventually_forall_le_of_isCompact`). Along an open map `g`, bounds
on compact sets of the products `J x * Gᵢ (g x)` with a continuous positive weight `J` give such
local bounds on the `Gᵢ` near the image
(`TauCeti.forall_mem_image_exists_mem_nhds_eventually_forall_le_of_isCompact_mul`).

Along an open map out of a weakly locally compact space, every compact subset of the range lies in
the image of a compact set (`IsOpenMap.exists_isCompact_subset_image`); if the map is continuous,
every closed compact subset of the range is exactly such an image
(`IsOpenMap.exists_isCompact_image_eq`). This is how a compactness statement about a quotient, such
as a group modulo a kernel, is pulled back to the group.

If a family `g i` converges jointly to `a₀` near `z` along a filter `l` and the target is locally
compact, then each neighbourhood of `a₀` contains a compact neighbourhood `B` of `a₀` and there is
an open neighbourhood of `z` that `g i` maps into `B` for all `i` eventually along `l`
(`Filter.Tendsto.exists_isCompact_eventually_mapsTo`). For a second family `f i` converging
jointly to `q` near `a₀`, there is one open neighbourhood `O` of `z` and compact neighbourhoods
`B` of `a₀` and `C` of `q` such that, for all `i` eventually along `l`, `g i` maps `O` into `B`
and `f i ∘ g i` maps `O` into `C` (`Filter.Tendsto.exists_isCompact_eventually_mapsTo_comp`).

A continuous injection out of a weakly locally compact space into a Hausdorff space is a
topological embedding on an open neighbourhood of any compact set
(`Continuous.exists_opens_isEmbedding_restrict`). Removing a point from a locally compact `T₁`
space yields a locally compact subspace (`Subtype.instLocallyCompactSpaceNe`).

In a locally compact Hausdorff space, let `q` be continuous, above `a` off a compact set `Z`, and
such that every point is joined to `Z` by a preconnected set on which `q` does not increase. Then
for each open neighbourhood `U` of `Z`, the sublevels of `q` just above `a` lie in `U`, and their
closed versions are compact (`TauCeti.exists_gt_setOf_lt_subset_and_isCompact`). In particular
this holds for the sublevels of `q` just above `0` when `q ≤ 0` only on `Z` and rays
`a ↦ σ a x`, `a ∈ [0, 1]`, along which `q` does not increase, join every point to `Z`
(`TauCeti.exists_pos_setOf_lt_subset_and_isCompact`).
-/

public section

open Filter Set Topology

namespace TauCeti

end TauCeti

/-- Removing a point from a locally compact `T₁` space yields a locally compact subspace. -/
instance Subtype.instLocallyCompactSpaceNe {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T1Space X] {x₀ : X} : LocallyCompactSpace {x : X // x ≠ x₀} :=
  isClosed_singleton.isOpen_compl.locallyCompactSpace

section Tendsto

variable {κ Z A F : Type*} [TopologicalSpace Z] [TopologicalSpace A] [TopologicalSpace F]
  {l : Filter κ} {z : Z} {a₀ : A} {q : F}

end Tendsto
