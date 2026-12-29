/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/OpenPartialHomeomorph/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Topology.PartialHomeomorph.Basic

/-!
# Basic properties of open partial homeomorphisms

This file collects elementary topological facts about open partial homeomorphisms that are not
in Mathlib.

A chart of a manifold is an open partial homeomorphism `φ : M → E`, and subsets of `M` are often
built by pulling back sets from the model space, as `φ.symm '' K` for some `K ⊆ φ.target`. When
`K` is compact and `M` is Hausdorff, such a pulled-back set is closed in all of `M`, not just in
`φ.source`. This lets arguments that need closed subsets of `M` (for instance, the relative
Mayer–Vietoris sequence for the local homology groups `Hₖ(M, M ∖ A)`, whose complements must be
open) be applied to compact convex pieces of a chart.

The two closed-image statements hold for partial homeomorphisms whose source and target need not be
open, and are proved in that generality in `TauCeti.Topology.PartialHomeomorph.Basic`. They are
restated here in terms of the coercion and inverse of an open partial homeomorphism. Because the
source and target of an open partial homeomorphism are open, locally closed subsets of the source
or target are also sent to locally closed subsets of the ambient space.

## Main statements

* `OpenPartialHomeomorph.isClosed_image_symm_of_isCompact`: the inverse of an open partial
  homeomorphism from a Hausdorff space maps compact subsets of its target to closed sets.
* `OpenPartialHomeomorph.isClosed_image_of_closure_subset_target`: the image of a closed subset
  of the source is closed if its closure stays inside the target, without a compactness assumption.
* `OpenPartialHomeomorph.isLocallyClosed_image_of_subset_source`,
  `OpenPartialHomeomorph.isLocallyClosed_image_symm_of_subset_target`: an open partial homeomorphism
  and its inverse preserve locally closed subsets contained in their source or target.
* `OpenPartialHomeomorph.mem_source_and_apply_eq_of_eqOn_symm`: if the inverses of two open
  partial homeomorphisms agree on a subset `s` of the second target, a point of the first source
  mapped into `s` lies in the second source, with the same image.
* `OpenPartialHomeomorph.sourceRestrict`: the restriction of an open partial homeomorphism to its
  source, as a continuous map.
* `OpenPartialHomeomorph.imageCompact`: the compact image of a compact subset of the source.
* `OpenPartialHomeomorph.isOpenEmbedding_domRestrict`: its restriction to an open subset of the
  source is an open embedding.
* `OpenPartialHomeomorph.exists_isOpenEmbedding_range_eq`: its inverse, on the image of an open
  subset `U` of the source, is an open embedding of an open subset of the target space with range
  `U`.
* `Topology.IsOpenEmbedding.of_continuousOn_inverse`: a continuous map with a continuous inverse
  on an open set containing its range is an open embedding, being an open partial homeomorphism
  with source the whole space.
-/

public section

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y)

/-- The image under `e.symm` of a compact subset of `e.target` is closed when the source space
is Hausdorff. -/
lemma isClosed_image_symm_of_isCompact [T2Space X] {t : Set Y} (ht : IsCompact t)
    (hte : t ⊆ e.target) : IsClosed (e.symm '' t) :=
  e.toPartialHomeomorph.isClosed_image_symm_of_isCompact ht hte

/-- The image of a closed subset of the source is closed in the whole target space if its
closure does not leave the target of the partial homeomorphism. No compactness is required. -/
theorem isClosed_image_of_closure_subset_target {s : Set X} (hs : IsClosed s)
    (hse : s ⊆ e.source) (hclosure : closure (e '' s) ⊆ e.target) :
    IsClosed (e '' s) :=
  e.toPartialHomeomorph.isClosed_image_of_closure_subset_target hs hse hclosure

/-- Every point is in the source of the identity partial homeomorphism. -/
theorem mem_refl_source (x : X) : x ∈ (OpenPartialHomeomorph.refl X).source :=
  Set.mem_univ x

/-- **Charts with the same inverse on a set.** If the inverses of `e₁` and `e₂` agree on a subset
`s` of the target of `e₂`, a point of the source of `e₁` mapped into `s` by `e₁` lies in the source
of `e₂`, and `e₂` maps it to the same point. -/
theorem mem_source_and_apply_eq_of_eqOn_symm {e₁ e₂ : OpenPartialHomeomorph X Y} {s : Set Y}
    (hs : s ⊆ e₂.target) (h : Set.EqOn e₁.symm e₂.symm s) {x : X} (hx : x ∈ e₁.source)
    (hxs : e₁ x ∈ s) :
    x ∈ e₂.source ∧ e₂ x = e₁ x := by
  have hx' : e₂.symm (e₁ x) = x := by rw [← h hxs, e₁.left_inv hx]
  refine ⟨hx' ▸ e₂.map_target (hs hxs), ?_⟩
  conv_lhs => rw [← hx']
  exact e₂.right_inv (hs hxs)

/-- The restriction of an open partial homeomorphism to its source, as a continuous map. -/
def sourceRestrict : C(e.source, Y) :=
  ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩

/-- Restricting to the source agrees pointwise with the partial homeomorphism. -/
@[simp]
theorem sourceRestrict_apply (x : e.source) : e.sourceRestrict x = e x :=
  (rfl)

/-- The restriction to the source is an open embedding. -/
theorem isOpenEmbedding_sourceRestrict : Topology.IsOpenEmbedding e.sourceRestrict :=
  e.isOpenEmbedding_restrict

/-- The restriction of an open partial homeomorphism to an open subset of its source is an open
embedding. -/
theorem isOpenEmbedding_domRestrict {U : Set X} (hU : IsOpen U) (hUs : U ⊆ e.source) :
    Topology.IsOpenEmbedding (U.domRestrict e) :=
  e.isOpenEmbedding_restrict.comp
    (Topology.IsOpenEmbedding.inclusion hUs (hU.preimage continuous_subtypeVal))

/-- A point of the source is the only point of the source that `e` sends to its image. -/
theorem sourceRestrict_preimage {a : X} (ha : a ∈ e.source) :
    e.sourceRestrict ⁻¹' {e a} ⊆ ContinuousMap.subtypeVal e.source ⁻¹' {a} :=
  fun x hx ↦ e.injOn x.property ha hx

end OpenPartialHomeomorph

namespace Topology.IsOpenEmbedding

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

end Topology.IsOpenEmbedding
