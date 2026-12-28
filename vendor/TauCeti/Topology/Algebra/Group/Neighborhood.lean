/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Group/Neighborhood.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Group.Neighborhood
import TauCeti.Topology.Compactness.Compact

/-!
# Identity neighbourhoods under translation

Continuous left translations transport identity-neighbourhood descriptions to every point of a
group. In particular, a group homomorphism is inducing exactly when it induces the neighbourhood
filter at the identity. A local parametrisation of a subgroup likewise transports to every point
of the subgroup, for use both in exponential charts and in subgroup atlases.

## Main results

* `TauCeti.isInducing_iff_nhds_one` characterises inducing group homomorphisms by the neighbourhood
  filters at the identity, assuming only continuous left translations on both groups.
* `TauCeti.isInducing_iff_nhds_zero` is the additive counterpart.
* `TauCeti.continuous_of_tendsto_nhds_one` proves continuity of a monoid homomorphism tending to
  `1` at `1`, assuming only continuous left translations on both domain and codomain;
  `TauCeti.continuous_of_tendsto_nhds_zero` is the additive counterpart.
* `TauCeti.preimage_mul_mem_nhds_one` and `TauCeti.frontier_preimage_mul` move a neighbourhood
  of `p` to one of the identity, and a frontier, along left multiplication by `p`;
  `TauCeti.preimage_add_mem_nhds_zero` and `TauCeti.frontier_preimage_add` are the additive
  counterparts.
* `IsCompact.lebesgue_number_lemma_nhds_one`: a compact set covered by neighbourhoods of its points
  has a single identity neighbourhood `V` such that each translate `x * V`, `x ∈ K`, lies in
  a member of the cover that may depend on `x`; `IsCompact.lebesgue_number_lemma_nhds_zero` is
  the additive counterpart.
* `Subgroup.eventually_mem_iff_exists_mul_eq_of_mem` transports an eventual identity-neighbourhood
  characterisation `f y = x` to the translated form `g * f y = x` near `g ∈ K`.
* `AddSubgroup.eventually_mem_iff_exists_add_eq_of_mem` is the additive counterpart.

For the translation lemmas the only regularity required is continuity of left translations
(`ContinuousConstSMul G G`, or `ContinuousConstVAdd G G` additively); in a group this already
makes every left translation a homeomorphism. The Lebesgue number lemmas instead require joint
continuity of multiplication (`ContinuousMul M`, or `ContinuousAdd M` additively) on a
`[MulOneClass M]` (or `[AddZeroClass M]`); they specialise
`IsCompact.lebesgue_number_lemma_of_tendsto` to `F (x, v) = x * v`.
-/

public section

open Filter
open scoped Topology

variable {G : Type*} [TopologicalSpace G] [Group G] [ContinuousConstSMul G G]

namespace TauCeti

/-- The preimage of a neighbourhood of `p` under left multiplication by `p` is a neighbourhood of
the identity. -/
@[to_additive
  /-- The preimage of a neighbourhood of `p` under left addition of `p` is a neighbourhood of
  zero. -/]
theorem preimage_mul_mem_nhds_one {s : Set G} {p : G} (hp : s ∈ 𝓝 p) :
    (p * ·) ⁻¹' s ∈ 𝓝 (1 : G) :=
  (continuous_const_smul p).continuousAt.preimage_mem_nhds (by simpa using hp)

/-- The frontier of the preimage of `s` under left multiplication by `p` is the preimage of the
frontier of `s`. -/
@[to_additive
  /-- The frontier of the preimage of `s` under left addition of `p` is the preimage of the
  frontier of `s`. -/]
theorem frontier_preimage_mul (s : Set G) (p : G) :
    frontier ((p * ·) ⁻¹' s) = (p * ·) ⁻¹' frontier s :=
  ((Homeomorph.smul p).preimage_frontier s).symm

end TauCeti

namespace IsCompact

end IsCompact

namespace Subgroup

end Subgroup

end
