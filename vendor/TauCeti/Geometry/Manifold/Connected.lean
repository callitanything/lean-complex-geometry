/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Connected.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Topology.ConnectedComponents
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Removing a discrete set from a connected manifold

A connected topological manifold modelled on a real seminormed space `E` of dimension greater than
one stays connected when a closed discrete set is removed. When the model space is normed, this
applies in particular to finite sets. For a compact Riemann surface this is the statement that the
complement of finitely many points, such as the preimage of the branch values of a holomorphic map,
is connected.

The local input is that every point has arbitrarily small neighbourhoods whose punctured versions
are connected: in a chart these are punctured balls of `E`
(`TauCeti.isConnected_ball_sdiff_singleton`). The global argument is
`TauCeti.isPreconnected_compl_of_isDiscrete`. Only the charted-space structure is used, with the
model space `E` itself; no smoothness of the transition maps is needed.

## Main declarations

* `TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton`: every point of the manifold has
  arbitrarily small neighbourhoods whose punctured versions are connected.
* `TauCeti.isPreconnected_compl_of_isDiscrete_of_one_lt_rank`: removing a closed discrete set from
  a preconnected manifold leaves it preconnected.
* `TauCeti.isConnected_compl_of_isDiscrete_of_one_lt_rank`: removing a closed discrete set from a
  connected manifold leaves it connected.
* `TauCeti.isConnected_compl_of_finite_of_one_lt_rank`: the special case of a finite set.
* `TauCeti.isPathConnected_compl_of_isDiscrete_of_one_lt_rank`: since a manifold is locally path
  connected, the complement of a closed discrete set in a connected manifold is even path
  connected.
* `TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank`: the special case of a finite set.
* `TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank`: closed discrete
  deletion inside a preconnected open subset.
-/

public section

open Metric Set Topology

namespace TauCeti

variable {E X : Type*} [TopologicalSpace X]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]

/-- In a manifold modelled on a real seminormed space of dimension greater than one, every point `x`
has arbitrarily small neighbourhoods `V` with `V \ {x}` connected. -/
theorem exists_mem_nhds_subset_isConnected_sdiff_singleton (h : 1 < Module.rank ℝ E) (x : X)
    {U : Set X} (hU : U ∈ 𝓝 x) : ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}) :=
  exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source h (chartAt E x)
    (mem_chart_source E x) hU

/-- Removing a closed discrete set from a preconnected open subset of a manifold of real
dimension greater than one leaves it preconnected. -/
theorem isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
    (h : 1 < Module.rank ℝ E) {U s : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hs : IsClosed s) (hd : IsDiscrete s) : IsPreconnected (U \ s) :=
  hUc.sdiff_of_isDiscrete (hs.preimage continuous_subtypeVal)
    (hd.preimage continuous_subtypeVal.continuousOn Subtype.val_injective)
    fun x _ _ hW ↦ exists_mem_nhds_subset_isConnected_sdiff_singleton
      (X := (⟨U, hU⟩ : TopologicalSpace.Opens X)) h x hW

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]

end TauCeti
