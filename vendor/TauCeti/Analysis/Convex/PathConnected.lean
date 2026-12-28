/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Convex/PathConnected.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.LocallyFinite
import TauCeti.Topology.Algebra.Module.LocallyContractible

/-!
# Convex sets are locally path-connected

A convex subset `s` of a real topological vector space is locally path-connected
(`Convex.locallyPathConnectedSpace'`), as an immediate consequence of strong local contractibility
(`Convex.stronglyLocallyContractibleSpace`).

Mathlib's `Convex.locallyPathConnectedSpace` proves this for locally convex spaces only; balanced
neighbourhoods of zero exist in every real topological vector space, so local convexity is not
needed. This covers, for instance, convex subsets of the spaces `Lᵖ` with `0 < p < 1`, which are
not locally convex. A locally finite union of closed convex sets is also locally path-connected,
since near any point only the sets containing that point contribute to the union.

A set closed under scaling by every `t ∈ [0, 1]` is preconnected
(`TauCeti.isPreconnected_of_forall_smul_mem`): it is empty, or it is star-convex about the origin.
-/

public section

open Set
open scoped Topology

/-- A convex subset of a real topological vector space is locally path-connected. -/
theorem Convex.locallyPathConnectedSpace' {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E} (hs : Convex ℝ s) :
    LocallyPathConnectedSpace s :=
  have := hs.stronglyLocallyContractibleSpace
  inferInstance

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {s : Set E}

namespace TauCeti

end TauCeti
