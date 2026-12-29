/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/DiscreteSubset.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Separation.Hausdorff

import TauCeti.Topology.Connected.Basic

/-!
# Punctured neighbourhoods of discrete subsets

If the trace `U ∩ S` of `S` on `U` is discrete, every point `x ∈ U ∩ S` is isolated in `U ∩ S`, so
`U \ S` belongs to the relative punctured neighbourhood filter `𝓝[U \ {x}] x`
(`IsDiscrete.sdiff_mem_nhdsWithin`). When `U` is open, `𝓝[U \ {x}] x = 𝓝[≠] x`, giving the ambient
punctured neighbourhood membership `U \ S ∈ 𝓝[≠] x` (`IsOpen.sdiff_mem_nhdsNE_of_isDiscrete`).
In a locally compact T1 space, removing from an open set `U` a set `S` which meets every compact
subset of `U` in finitely many points, such as the bubbling points of a sequence of Floer solutions,
leaves an open set (`IsOpen.sdiff_of_forall_finite_inter`).

A point `x` of a T1 space is isolated as soon as some function `f` into a Hausdorff space, tending
to `y` along the cofinite filter, is continuous at `x` with `f x ≠ y`
(`Filter.Tendsto.isOpen_singleton_of_cofinite`): near `x` the values of `f` stay away from `y`,
which happens only finitely often. For instance, a summable real-valued function that is continuous
at `x` and nonzero there is one such `f`, with `y = 0`.

On a connected compact space, a dependent function `s` which is not identically zero, and which near
every point either vanishes identically or has no zero other than that point, has finitely many
zeros (`TauCeti.finite_setOf_eq_zero_of_forall_eventually`): by
`TauCeti.eq_zero_of_eventually_eq_zero_of_forall_eventually`, `s` vanishes near no point, so its
nonzero set is codiscrete, and a codiscrete subset of a compact space is cofinite.

In a T1 space, a set is closed and discrete exactly when it meets some neighbourhood of each point
in a finite set (`TauCeti.isClosed_and_isDiscrete_iff_forall_finite_inter`).

## Main results

* `IsDiscrete.sdiff_mem_nhdsWithin`: `U \ S ∈ 𝓝[U \ {x}] x` whenever `U ∩ S` is discrete and
  `x ∈ U ∩ S`.
* `IsOpen.sdiff_mem_nhdsNE_of_isDiscrete`: `U \ S ∈ 𝓝[≠] x` whenever `U` is open, `U ∩ S` is
  discrete, and `x ∈ U ∩ S`.
* `IsOpen.sdiff_of_forall_finite_inter`: in a locally compact T1 space, `U \ S` is open whenever
  `U` is open and `S` meets every compact subset of `U` in a finite set.
* `Filter.Tendsto.isOpen_singleton_of_cofinite`: in a T1 space, `{x}` is open if some `f` into a
  Hausdorff space with `f → y` along the cofinite filter is continuous at `x` with `f x ≠ y`.
* `TauCeti.finite_setOf_eq_zero_of_forall_eventually`: on a connected compact space, a function
  which is not identically zero, and near each point vanishes identically or has no other zero, has
  finitely many zeros.
* `TauCeti.isClosed_and_isDiscrete_iff_forall_finite_inter`: in a T1 space, a set is closed and
  discrete exactly when it meets some neighbourhood of each point in a finite set.
-/

public section

open Filter Set Topology

/-- If `U ∩ S` is discrete, then `U \ S` is a punctured neighbourhood within `U` of every point of
`U ∩ S`. -/
theorem IsDiscrete.sdiff_mem_nhdsWithin {X : Type*} [TopologicalSpace X] {U S : Set X}
    (hS : IsDiscrete (U ∩ S)) {x : X} (hxU : x ∈ U) (hxS : x ∈ S) :
    U \ S ∈ 𝓝[U \ {x}] x := by
  have hdisj : (U ∩ S)ᶜ ∈ 𝓝[≠] x :=
    disjoint_principal_right.1 (disjoint_iff.2 (isDiscrete_iff_nhdsNE.1 hS x ⟨hxU, hxS⟩))
  rw [Set.sdiff_eq, Set.inter_comm, nhdsWithin_inter']
  filter_upwards [mem_inf_of_left hdisj, mem_inf_of_right (mem_principal_self U)] with y hyS hyU
  exact ⟨hyU, fun h ↦ hyS ⟨hyU, h⟩⟩

/-- If `U` is open and `U ∩ S` is discrete, then `U \ S` is a punctured neighbourhood of every point
of `U ∩ S`. -/
theorem IsOpen.sdiff_mem_nhdsNE_of_isDiscrete {X : Type*} [TopologicalSpace X] {U S : Set X}
    (hU : IsOpen U) (hS : IsDiscrete (U ∩ S)) {x : X} (hxU : x ∈ U) (hxS : x ∈ S) :
    U \ S ∈ 𝓝[≠] x := by
  have h := hS.sdiff_mem_nhdsWithin hxU hxS
  rwa [Set.sdiff_eq, Set.inter_comm,
    nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hU.mem_nhds hxU))] at h

namespace TauCeti

end TauCeti
