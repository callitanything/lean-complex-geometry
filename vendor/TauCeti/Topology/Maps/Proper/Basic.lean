/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Maps/Proper/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Sequences

/-!
# Proper maps: compact domains, composition with homeomorphisms, products and pullbacks

Composing with a homeomorphism on either side neither creates nor destroys properness, in the
pattern of Mathlib's `Homeomorph.comp_isOpenMap_iff`.

Mathlib's `IsProperMap.prodMap` says that a product of two proper maps is proper. This file
proves the converse: if `Prod.map f g` is proper and the source of `g` is nonempty, then `f` is
proper, and symmetrically. No separation axiom is needed. An ultrafilter on the source of `f`
along which `f` converges is pushed into the product along a slice `x ↦ (x, z)`, and a limit of
the pushed ultrafilter projects to a limit of the original one.

The nonemptiness hypotheses cannot be dropped: a map out of an empty space is proper, so
`Prod.map f g` is proper for every `f` when the source of `g` is empty.

## Main declarations

* `IsProperMap.compactSpace` and `IsProperMap.sigmaCompactSpace`: the domain of a proper map to a
  compact (respectively sigma-compact) space is compact (respectively sigma-compact).
* `IsProperMap.continuous_of_codRestrict` and `IsProperMap.isCompact_preimage_of_codRestrict`: a
  map proper into a subset of its codomain is continuous, and pulls back the compact sets
  contained in that subset to compact sets.
* `IsProperMap.codRestrict_connectedComponentIn`: a proper map restricted to a connected component
  of the preimage of a set `s` is proper as a map into `s`.
* `IsProperMap.exists_subseq_tendsto`: a sequence whose image under a proper map converges has a
  convergent subsequence over that limit, when the source is first-countable.
* `Homeomorph.comp_isProperMap_iff` and `Homeomorph.comp_isProperMap_iff'`: properness is
  invariant under composition with a homeomorphism.
* `IsProperMap.sumElim`: a map out of a disjoint union whose restrictions to both summands are
  proper is proper.
* `IsProperMap.of_prodMap_left` and `IsProperMap.of_prodMap_right`: the factors of a proper
  product map with nonempty sources are proper.
* `isProperMap_prodMap_iff`: for nonempty sources, `Prod.map f g` is proper exactly when `f` and
  `g` are.
* `IsProperMap.of_isEmbedding_of_range_eq`: the pullback of a proper map along an embedding of its
  codomain is proper. This is Mathlib's `IsProperMap.restrictPreimage`, stated for a square of
  embeddings rather than for subtypes. The map `i` into the source only needs to be inducing.
* `Topology.IsInducing.isProperMap_iff_isClosed_range`: an inducing map is proper exactly when its
  range is closed, extending Mathlib's `Topology.IsClosedEmbedding.isProperMap` to non-injective
  maps.
* `IsProperMap.restrictPreimage_range_of_isInducing`: the converse direction, giving a proper
  restriction from a proper pullback along an inducing map.
* `IsProperMap.pullback_snd`: proper maps are stable under base change along continuous maps.
* `IsProperMap.exists_tendsto_of_tendsto_apply_prodMk`: ultrafilter convergence for a proper map
  `h : T × Y → W` evaluated at a variable first coordinate `φ z` that is continuous away from a
  set `A` where `t ↦ h (t, y)` is independent of `t`.
* `TauCeti.isProperMap_subtypeVal_iff`, `IsClosed.isProperMap_prodMk_left`,
  `IsClosed.isProperMap_prodMk_right`: properness of subspace inclusions and of sections into a
  product through a closed point.
* `TauCeti.isProperMap_iff_domRestrict_of_iUnion_eq_univ` and
  `IsClosed.isProperMap_iff_domRestrict_of_union_eq_univ`: a map whose source is covered by
  finitely many closed sets is proper if and only if its restriction to each piece is proper.
* `Continuous.isClosedEmbedding_fst_prod`: a parameter-preserving map `(p, x) ↦ (p, G (p, x))`
  with injective slices, compact second factor and Hausdorff target is a closed embedding.
-/

public section

open Filter Topology

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

namespace Homeomorph

end Homeomorph

variable {f : X → Y} {g : Z → W}

/-- The domain of a proper map to a sigma-compact space is sigma-compact. No separation axiom is
needed. -/
theorem IsProperMap.sigmaCompactSpace [SigmaCompactSpace Y] (hf : IsProperMap f) :
    SigmaCompactSpace X := by
  refine ⟨⟨fun n ↦ f ⁻¹' compactCovering Y n,
    fun n ↦ hf.isCompact_preimage (isCompact_compactCovering Y n), ?_⟩⟩
  rw [← Set.preimage_iUnion, iUnion_compactCovering, Set.preimage_univ]

namespace TauCeti

end TauCeti
