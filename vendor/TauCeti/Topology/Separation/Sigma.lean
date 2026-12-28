/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Separation/Sigma.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Regular

/-!
# Separation properties of disjoint unions

Mathlib proves that a disjoint union `Σ i, X i` of Hausdorff spaces is Hausdorff
(`Sigma.t2Space`). This file adds that a disjoint union of `T₁` spaces is `T₁`
(`Sigma.t1Space`), which Mathlib does not provide, that a disjoint union of regular spaces is
regular (`Sigma.regularSpace`), so that a disjoint union of `T₃` spaces is `T₃`, and that a
disjoint union of normal spaces is normal (`Sigma.normalSpace`). Each summand is an open and
closed subspace, so separating open or closed neighbourhoods constructed inside each summand stay
open or closed in the disjoint union.

Disjoint unions of disks are the spaces along which cells are attached to a cell complex, and
their regularity and normality are used to separate points and closed subsets across attached
cells.
-/

public section

open Set Topology

/-- A disjoint union of regular spaces is regular. -/
instance Sigma.regularSpace {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, RegularSpace (X i)] : RegularSpace (Σ i, X i) := by
  refine .of_exists_mem_nhds_isClosed_subset fun ⟨i, x⟩ s hs ↦ ?_
  rw [← IsOpenEmbedding.sigmaMk.map_nhds_eq] at hs
  obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset hs
  exact ⟨Sigma.mk i '' t, IsOpenEmbedding.sigmaMk.map_nhds_eq x ▸ Filter.image_mem_map ht,
    isClosedMap_sigmaMk _ htc, Set.image_subset_iff.2 hts⟩
