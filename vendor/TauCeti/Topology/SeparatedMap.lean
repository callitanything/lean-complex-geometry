/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Modified copy of TauCeti/Topology/SeparatedMap.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Covering.Basic

/-!
# Separated and locally injective maps

A continuous separated map `f : X → Y` separates the points of each fibre by disjoint open sets,
and continuity pulls back the separation of points with distinct images when `Y` is Hausdorff.
So the source of a continuous separated map to a Hausdorff space is Hausdorff. Covering maps are
separated (`IsCoveringMap.isSeparatedMap`), so the total space of a covering of a Hausdorff space
is Hausdorff.

The fibers of a locally injective map are discrete
(`IsLocallyInjective.isDiscrete_preimage_singleton`), so a compact subset of one fiber is finite
(`IsLocallyInjective.finite_preimage_singleton_inter`), and every fiber of a locally injective map
out of a compact space is finite (`IsLocallyInjective.finite_preimage_singleton`); this needs no
topology on the codomain.
On a Hausdorff space, the neighbourhoods on which a locally injective map is injective can be
chosen pairwise disjoint over any finite set
(`IsLocallyInjective.exists_isOpen_injOn_pairwiseDisjoint`).
For a continuous locally injective map into a Hausdorff space, distinct equal-image pairs
form a closed set (`IsLocallyInjective.isClosed_setOf_apply_eq_and_ne`).
A continuous section of a continuous locally injective map over an open set has open image
(`IsLocallyInjective.isOpen_image_of_leftInvOn`).
For a separated, locally injective map, such as a covering map or any locally injective map with
Hausdorff total space, two sections over a preconnected set that are continuous on that set and
agree at one of its points agree on all of it (`IsSeparatedMap.eqOn_of_leftInvOn`). Two lifts of a
map injective on a preconnected set, different at one of its points, have disjoint images on it
(`IsSeparatedMap.disjoint_image_of_eqOn_comp`).
A continuous section of a continuous, separated, locally injective map with preconnected total
space is a two-sided inverse (`IsSeparatedMap.leftInverse_of_rightInverse`), so such a map is a
homeomorphism as soon as it has a continuous section
(`IsSeparatedMap.isHomeomorph_of_rightInverse`).

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y}

/-- The source of a continuous separated map to a Hausdorff space is Hausdorff. -/
theorem IsSeparatedMap.t2Space (sep : IsSeparatedMap f) (hf : Continuous f) : T2Space X := by
  refine t2Space_iff_disjoint_nhds.2 fun x y hxy ↦ ?_
  by_cases h : f x = f y
  · exact isSeparatedMap_iff_disjoint_nhds.1 sep x y h hxy
  · exact (Filter.disjoint_comap (disjoint_nhds_nhds.2 h)).mono (hf.tendsto x).le_comap
      (hf.tendsto y).le_comap

/-- The total space of a covering of a Hausdorff space is Hausdorff. -/
theorem IsCoveringMap.t2Space (hf : IsCoveringMap f) : T2Space X :=
  hf.isSeparatedMap.t2Space hf.continuous

section IsLocallyInjective

open Set

variable {E B : Type*} [TopologicalSpace E] {p : E → B}

end IsLocallyInjective
