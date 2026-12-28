/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/OpenPartialHomeomorph/Composition.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import TauCeti.Logic.Equiv.PartialEquiv

/-!
# Composing and restricting open partial homeomorphisms

This file supplements `Mathlib.Topology.OpenPartialHomeomorph.Composition`:

* `OpenPartialHomeomorph.image_trans_source_inter`,
  `OpenPartialHomeomorph.image_restrOpen_source_inter`,
  `OpenPartialHomeomorph.image_symm_trans_source_inter`, and
  `OpenPartialHomeomorph.image_restrOpen_symm_trans_source_inter`: equational image-transport
  formulas for compositions `e.trans e'`, open restrictions `e.restrOpen u hu`, and chart
  transitions `e.symm.trans e'`.
* `OpenPartialHomeomorph.mem_target_and_mem_source_of_mem_symm_trans_source`: a point of the
  source of a chart transition `e.symm.trans e'` lies in the target of `e`, and `e.symm` sends it
  into the source of `e'`; the open-partial-homeomorphism form of
  `PartialEquiv.mem_target_and_mem_source_of_mem_symm_trans_source`.
* `OpenPartialHomeomorph.eventuallyEq_comp_symm_comp`: near a point of the source of `e`, a map
  `f` agrees with `(f ∘ e.symm) ∘ e`, its reading in the chart composed with the chart; and
  `OpenPartialHomeomorph.eventuallyEq_comp_of_eqOn_comp_symm`: if that reading agrees with `g` on an
  open set, then `f` agrees with `g ∘ e` near the points of the source that `e` maps there.
* `Homeomorph.refl_transOpenPartialHomeomorph`: precomposing an open partial homeomorphism with
  `Homeomorph.refl` changes nothing; together with `Homeomorph.trans_transOpenPartialHomeomorph`
  this makes `Homeomorph.transOpenPartialHomeomorph` an action of homeomorphisms.
* `Homeomorph.symm_transOpenPartialHomeomorph_transOpenPartialHomeomorph` and
  `Homeomorph.transOpenPartialHomeomorph_symm_transOpenPartialHomeomorph`: precomposing with a
  homeomorphism and then with its inverse, in either order, changes nothing.
* `Homeomorph.eventuallyEq_symm_comp_transOpenPartialHomeomorph` and
  `Homeomorph.symm_eventuallyEq_symm_transOpenPartialHomeomorph_comp`: near a point of the
  source, `h` is recovered from `h.transOpenPartialHomeomorph e` by applying `e.symm`, and `h.symm`
  from `e` by applying the inverse of `h.transOpenPartialHomeomorph e`.
-/

public section

open Topology

namespace OpenPartialHomeomorph

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Near a point `x` of the source of `e`, a map `f` is recovered from its reading `f ∘ e.symm` in
the chart by composing with `e`. -/
theorem eventuallyEq_comp_symm_comp {α : Type*} (e : OpenPartialHomeomorph X Y) {f : X → α}
    {x : X} (hx : x ∈ e.source) : f =ᶠ[𝓝 x] (f ∘ e.symm) ∘ e :=
  (e.eventually_left_inverse hx).mono fun _ hy ↦ by simp [hy]

/-- If `f` read in the chart `e` agrees with `g` on an open set `V`, then `f` agrees with `g ∘ e`
near every point of the source of `e` that `e` maps into `V`. -/
theorem eventuallyEq_comp_of_eqOn_comp_symm {α : Type*} (e : OpenPartialHomeomorph X Y)
    {f : X → α} {g : Y → α} {V : Set Y} (hV : IsOpen V) (hfg : Set.EqOn (f ∘ e.symm) g V) {x : X}
    (hx : x ∈ e.source) (hxV : e x ∈ V) : f =ᶠ[𝓝 x] g ∘ e := by
  have h : f ∘ e.symm =ᶠ[𝓝 (e x)] g := Filter.eventually_of_mem (hV.mem_nhds hxV) hfg
  exact (e.eventuallyEq_comp_symm_comp hx).trans (h.comp_tendsto (e.continuousAt hx))

end OpenPartialHomeomorph

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable {Z : Type*} [TopologicalSpace Z]

end Homeomorph
