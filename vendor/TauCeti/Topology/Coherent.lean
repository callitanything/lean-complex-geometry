/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Coherent.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Coherent
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Coherent covers: gluing maps, products, compact subsets and compact generation

A space `X` carries the topology coherent with a family of subsets `S i`
(`Topology.IsCoherentWith (Set.range S)`) when a set is open as soon as its trace on each `S i` is
open in `S i`. The union of the skeleta of a CW complex carries such a topology, and so does any
space covered by a family of subsets each point has a neighbourhood in.

When the `S i` cover `X`, this file records four consequences.

* Continuous maps on the `S i` which agree on overlaps glue to a continuous map on `X`
  (`ContinuousMap.liftCoherent`). This is the coherent analogue of Mathlib's
  `ContinuousMap.liftCover`, which asks instead that every point have a neighbourhood in some
  `S i`.
* If `Z` is locally compact, then `Z × X` carries the topology coherent with the products
  `Z × S i` (`Topology.IsCoherentWith.univ_prod`). In particular, with `Z` the unit interval,
  homotopies defined on the `S i` and agreeing on overlaps glue to a homotopy on `X`.
* If `X` and `Z` are the unions of increasing sequences `A n` and `B n` of locally compact
  subspaces and carry the topologies coherent with them, then `X × Z` carries the topology
  coherent with the products `A n ×ˢ B n` (`Topology.IsCoherentWith.prod`), although neither
  factor need be locally compact. Around a point of a set whose traces on the `A n ×ˢ B n` are
  open, the tube lemma and the local compactness of the `A n` and `B n` grow compact
  neighbourhoods `P k ×ˢ Q k` inside it stage by stage
  (`TauCeti.exists_mem_nhdsSetWithin_isCompact_prod_subset`). The unions of the `P k` and of the
  `Q k` are open, as each `P k` is a neighbourhood of the previous one within an `A n`
  (`Topology.IsCoherentWith.isOpen_iUnion_of_mem_nhdsSetWithin`). This is Hatcher's argument for
  products of CW complexes with countably many cells.
* If `X` is `T1` and the cover is an increasing sequence `A 0 ⊆ A 1 ⊆ ⋯`, every compact subset
  of `X` lies in some `A n` (`Topology.IsCoherentWith.exists_subset_of_isCompact`), so maps from
  compact spaces factor through a finite stage.

The covering hypothesis cannot be dropped in the second statement: points outside every `S i`
form an open discrete subspace of `X`, while their products with `Z` need not be discrete.

A space carrying the topology coherent with compactly generated subspaces is compactly generated
(`Topology.IsCoherentWith.uCompactlyGeneratedSpace`). With the third statement, the product of two
`k_ω`-spaces, unions of increasing sequences of compact Hausdorff subspaces carrying the topologies
coherent with them, is compactly generated.

Finally, a set is closed as soon as it meets every member of the family in a closed subset of `X`
(`Topology.IsCoherentWith.isClosed_of_forall_isClosed_inter`), a restatement of
`Topology.IsCoherentWith.isClosed_iff` with intersections in place of preimages in the subtypes.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Appendix, Theorem A.6.
* S. P. Franklin and B. V. Smith Thomas, *A survey of `k_ω`-spaces*, Topology Proc. 2 (1977),
  111–124.
-/

public section

universe u

open Set

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {ι : Type*} {S : ι → Set X}

namespace Topology.IsCoherentWith

end Topology.IsCoherentWith

namespace ContinuousMap

variable (S) (φ : ∀ i, C(S i, Z))
  (hφ : ∀ (i j) (x : X) (hxi : x ∈ S i) (hxj : x ∈ S j), φ i ⟨x, hxi⟩ = φ j ⟨x, hxj⟩)
  (hS : Topology.IsCoherentWith (range S)) (hSX : ⋃ i, S i = univ)

/-- Continuous maps `φ i` on the members of a cover `S i` of `X` which agree on overlaps glue to a
continuous map on `X`, provided `X` carries the topology coherent with the cover. -/
noncomputable def liftCoherent : C(X, Z) :=
  mk (Set.liftCover S (fun i ↦ φ i) hφ hSX) <| hS.continuous_iff.2 <| forall_mem_range.2 fun i ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    simpa +unfoldPartialApp only [Set.domRestrict, Set.liftCover_coe] using map_continuous (φ i)

variable {S φ hφ hS hSX}

@[simp]
theorem liftCoherent_coe {i : ι} (x : S i) : liftCoherent S φ hφ hS hSX x = φ i x := by
  rw [liftCoherent, coe_mk, Set.liftCover_coe _]

end ContinuousMap

/-- If `X` carries the topology coherent with a family `S` of subsets, then a set which meets every
member of `S` in a closed set is closed. -/
theorem Topology.IsCoherentWith.isClosed_of_forall_isClosed_inter {X : Type*} [TopologicalSpace X]
    {S : Set (Set X)} (hS : IsCoherentWith S) {t : Set X} (ht : ∀ s ∈ S, IsClosed (t ∩ s)) :
    IsClosed t := by
  refine hS.isClosed_iff.2 fun s hs ↦ ?_
  have := (ht s hs).preimage (continuous_subtypeVal (p := (· ∈ s)))
  rwa [preimage_inter, Subtype.coe_preimage_self, inter_univ] at this
