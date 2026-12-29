/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Connected/TotallyDisconnected.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Separation.Basic

/-!
# Total disconnectedness of discrete sets and of a universe lift

A discrete set is totally disconnected, since a preconnected discrete set has at most one point.
In a `T₁` space every finite set is discrete (`Set.Finite.isDiscrete`), which is how a finite
ω-limit set is shown to be a single point. Likewise a continuous map from a preconnected space to a
discrete space is constant, so it is the constant map at its limit along any nontrivial filter
(`Continuous.eq_const_of_tendsto`). In a totally disconnected space every connected component is
a single point, so the projection to the connected components is injective
(`ConnectedComponents.mk_injective`).

The universe lift `ULift X` of a topological space embeds into `X` via `ULift.down`
(`Topology.IsEmbedding.uliftDown`), so it is totally disconnected when `X` is. Mathlib records the
analogous transport for compactness (`ULift.compactSpace`) and the separation axioms; this instance
completes the profinite instance stack on `ULift X`, which the universal properties of free
pro-`p` groups need when a target group has to be lifted to the universe of the generating set.
-/

public section

universe u v

/-- On a totally disconnected space every connected component is a single point, so the projection
to the connected components is injective. -/
theorem ConnectedComponents.mk_injective {X : Type*} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] :
    Function.Injective (ConnectedComponents.mk : X → ConnectedComponents X) := fun x y h ↦ by
  simpa using ConnectedComponents.coe_eq_coe.1 h
