/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sets/Compacts.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Sets.BaseChangeNhds
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.Compactness.LocallyCompact
public import TauCeti.Topology.Sets.Opens

/-!
# Images and preimages of compact sets

Mathlib's `TopologicalSpace.Compacts.properPreimage hf : Compacts β → Compacts α` takes a compact
set to its preimage under a proper map `f : α → β`. This file records that it is functorial in
`f` and preserves `⊥`, `⊔` and `⊓`. It is the operation through which the cohomology with compact
supports of a space, a colimit over its compact subsets, is contravariant in proper maps. With no
hypothesis on the spaces, the preimages of the open neighbourhoods of `K` are cofinal among the
open neighbourhoods of `f⁻¹(K)` (`TopologicalSpace.Compacts.baseChangeOpenNhdsByProperPreimage`),
as Mathlib shows for compact neighbourhoods when the target is locally compact Hausdorff. It also
records that Mathlib's image `TopologicalSpace.Compacts.map` is monotone, which makes cohomology
with compact supports covariant in open embeddings, and that it preserves `⊥` and `⊔`, and `⊓` for
an injective map. When the source is locally compact, every compact neighbourhood of `f(K)` is a
neighbourhood of `f(K')` for some compact neighbourhood `K'` of `K`
(`TopologicalSpace.Compacts.exists_mem_compactNhds_mem_compactNhds_map`), so the images of the
compact neighbourhoods of `K` are cofinal among the compact neighbourhoods of `f(K)`
(`TopologicalSpace.Compacts.exists_map_le_of_mem_compactNhds`). A compact set lies in one member
of a directed open cover (`TopologicalSpace.Compacts.exists_subset_of_iSup_eq_top`). A compact set
whose interior contains `K` is a compact neighbourhood of `K`
(`TopologicalSpace.Compacts.compactNhdsOfSubsetInterior`); in a weakly locally compact space every
compact set has one, and a compact neighbourhood of `K` is one of every smaller compact set
(`TopologicalSpace.Compacts.compactNhds_anti`). Open sets containing two compact sets
together contain their union (`TopologicalSpace.Compacts.coe_sup_subset_coe_sup`). In an R₁
space, for instance a Hausdorff space, a compact set covered by two open sets is the union of two
compact sets, one inside each of them (`TopologicalSpace.Compacts.exists_sup_eq_of_subset_union`),
and a compact set covered by any family of open sets lies under the union of finitely many compact
sets, each inside a member of the family
(`TopologicalSpace.Compacts.exists_finset_le_sup_of_subset_iUnion`).
The coercion of compact sets to sets is a monotone map (`TopologicalSpace.Compacts.coeOrderHom`).
In a Hausdorff space, viewing a compact set as a closed set is monotone, and so a functor
(`TopologicalSpace.Compacts.toClosedsFunctor`). In a
locally compact space, a closed set disjoint from a compact set `K` misses some compact
neighbourhood of `K` (`TopologicalSpace.Compacts.exists_mem_compactNhds_disjoint`); local homology
along `K` is the colimit over the compact neighbourhoods of `K`.
A compact open set is nonempty exactly when it is not `⊥`
(`TopologicalSpace.CompactOpens.coe_nonempty`), as Mathlib records for compact sets.
`TopologicalSpace.Compacts.mem_inf_compl_toCloseds` describes the intersection of an open set with
the open complement of a compact set of a Hausdorff space. Finally, inducing maps pull back compact
sets contained in their range (`IsInducing.preimageCompacts`).

In a compact Hausdorff space, a finite categorical product of compact sets is their intersection
(`TopologicalSpace.Compacts.coe_piObj`), so it lies in the product of any open sets containing
its factors (`TopologicalSpace.Compacts.coe_piObj_subset_piObj`).
-/

public section

open Set

namespace TopologicalSpace.Compacts

section ProperPreimage

universe u

variable {α β γ : Type u} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

end ProperPreimage

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

/-- The image of compact sets under a continuous map is monotone. -/
lemma map_mono (f : α → β) (hf : Continuous f) : Monotone (Compacts.map f hf) :=
  fun _ _ h ↦ image_mono h

/-- A compact set lies in one member of a directed family of open sets covering the space. -/
lemma exists_subset_of_iSup_eq_top {ι : Type*} [Nonempty ι] {U : ι → Opens α}
    (hU : Directed (· ≤ ·) U) (hcover : ⨆ i, U i = ⊤) (K : Compacts α) :
    ∃ i, (K : Set α) ⊆ U i :=
  K.isCompact.elim_directed_cover (fun i ↦ (U i : Set α)) (fun i ↦ (U i).isOpen)
    (fun x _ ↦ by simp [← Opens.coe_iSup, hcover]) (hU.mono_comp _ fun _ _ h ↦ h)

section CompactNhds

variable [LocallyCompactSpace α]

end CompactNhds

section PiObj

open CategoryTheory Limits

variable [CompactSpace α] [T2Space α] {J : Type*} [Finite J]

end PiObj

end TopologicalSpace.Compacts

namespace TopologicalSpace.NonemptyCompacts

variable {X : Type*} [TopologicalSpace X] [T2Space X]

end TopologicalSpace.NonemptyCompacts

namespace TopologicalSpace.CompactOpens

variable {α : Type*} [TopologicalSpace α]

end TopologicalSpace.CompactOpens

namespace Topology.IsInducing

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {f : α → β}

/-- The compact preimage of a compact set contained in the range of an inducing map.
Its carrier is definitionally the preimage, as for `Compacts.compactNhdsOfSubsetInterior`. -/
@[expose, simps] def preimageCompacts (hf : IsInducing f) {S : Set β} (hS : IsCompact S)
    (hSf : S ⊆ Set.range f) : TopologicalSpace.Compacts α :=
  ⟨f ⁻¹' S, hf.isCompact_preimage' hS hSf⟩

lemma subset_map_preimageCompacts (hf : IsInducing f) {S : Set β} (hS : IsCompact S)
    (hSf : S ⊆ Set.range f) :
    S ⊆ ((hf.preimageCompacts hS hSf).map f hf.continuous : Set β) :=
  (Set.image_preimage_eq_of_subset hSf).ge

end Topology.IsInducing
